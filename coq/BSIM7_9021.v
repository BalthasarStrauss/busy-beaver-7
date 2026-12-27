(* BSIM7_9021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922061783122 ops=41384117 p=8 *)
Lemma bsim_9021_00 : halts (TM_from_str "1RB0LG_1RC0RG_0LD0RD_0LE1LC_1RF1LD_1RA---_1LD1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384133). vm_cast_no_check (eq_refl (Some true)). Qed.
