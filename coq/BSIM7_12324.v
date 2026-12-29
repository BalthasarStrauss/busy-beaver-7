(* BSIM7_12324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55829383809 ops=28309668 p=12 *)
Lemma bsim_12324_00 : halts (TM_from_str "1RB0RD_1LC0LE_0LD1LB_1RE1LF_0RA1LG_0LD1RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28309684). vm_cast_no_check (eq_refl (Some true)). Qed.
