(* BSIM7_6712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=938249721042617 ops=184547961 p=12 *)
Lemma bsim_6712_00 : halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1RD_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 184547977). vm_cast_no_check (eq_refl (Some true)). Qed.
