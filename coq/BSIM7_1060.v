(* BSIM7_1060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1866911346490 ops=96582903 p=12 *)
Lemma bsim_1060_00 : halts (TM_from_str "1RB0LE_1RC0LD_1LB1LE_0LG1LC_1LB0RF_1RA1RF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96582919). vm_cast_no_check (eq_refl (Some true)). Qed.
