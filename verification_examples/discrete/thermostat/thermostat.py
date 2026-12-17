import pandas as pd
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import os

path = os.path.dirname(os.path.abspath(__file__))

data = pd.read_csv(
    os.path.join(path, "results_cruise_control.csv"),
    header=None,
    names=["distance", "speed", "acceleration", "lead_speed"]
)

dt = 0.1
t = [i * dt for i in range(len(data))]

fig, axs = plt.subplots(
    3,
    1,
    figsize=(12, 7),
)


axs[0].plot(t, data["distance"])

axs[0].set_ylabel("Distance")
axs[0].set_xlabel("Time (s)")
axs[0].grid(True)


axs[1].plot(t, data["speed"], color="red")

axs[1].set_ylabel("Speed")
axs[1].set_xlabel("Time (s)")
axs[1].grid(True)


axs[2].plot(t, data["acceleration"], color="black")

axs[2].set_ylabel("Acceleration")
axs[2].set_xlabel("Time (s)")
axs[2].grid(True)




# Titre
fig.suptitle("Continuous evolution of an automatic car", fontsize=16)

plt.tight_layout()

# Sauvegarde image
plt.savefig(
    os.path.join(path, "results_cruise_control.png"),
    dpi=300,
    bbox_inches="tight"
)

plt.show()