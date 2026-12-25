(* BSIM7_137.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 137) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26519112380810 ops=63497776 p=12 *)
Lemma bsim_137_00 : halts (TM_from_str "1RB0RC_0LC1LE_1LG1LD_1RE1RA_1LF0RD_1LB0LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63497792). vm_cast_no_check (eq_refl (Some true)). Qed.
