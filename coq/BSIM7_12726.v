(* BSIM7_12726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27767723011 ops=34014382 p=7 *)
Lemma bsim_12726_00 : halts (TM_from_str "1RB1LD_0RC1RD_0RD1RG_1RE1RB_1LF0LA_1RA0LF_0LF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34014398). vm_cast_no_check (eq_refl (Some true)). Qed.
