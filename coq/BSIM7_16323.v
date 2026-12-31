(* BSIM7_16323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45973651930345 ops=21313802 p=12 *)
Lemma bsim_16323_00 : halts (TM_from_str "1RB0LF_0RC1RB_1RD0RE_0RE1RG_1LF0RE_1LA0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21313818). vm_cast_no_check (eq_refl (Some true)). Qed.
