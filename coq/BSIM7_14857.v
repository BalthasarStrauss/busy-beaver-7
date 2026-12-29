(* BSIM7_14857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73536817082033 ops=22173344 p=12 *)
Lemma bsim_14857_00 : halts (TM_from_str "1RB0RG_1RC0LC_1LD1RG_1RE0LD_1RF1LB_1LB0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22173360). vm_cast_no_check (eq_refl (Some true)). Qed.
