(* BSIM7_12074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76615821576983 ops=37346173 p=9 *)
Lemma bsim_12074_00 : halts (TM_from_str "1RB1RG_0LC0RC_0RA1LD_1RD1RE_1RB1LF_1LB0LE_0RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37346189). vm_cast_no_check (eq_refl (Some true)). Qed.
