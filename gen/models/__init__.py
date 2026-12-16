"""Device-model plug-ins. A config selects one by name (`model = "..."`)."""
import importlib

MODELS = ("level1t", "mobdeg")


def get(name: str):
    """The model module named by a config's `model` key."""
    if name not in MODELS:
        raise KeyError(f"unknown model {name!r}")
    return importlib.import_module(f"models.{name}")
