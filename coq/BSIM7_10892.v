(* BSIM7_10892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225730530635 ops=45909499 p=10 *)
Lemma bsim_10892_00 : halts (TM_from_str "1RB0RG_1LC1LE_1RE0LD_1LC1LF_1RA0RC_0LC0LF_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45909515). vm_cast_no_check (eq_refl (Some true)). Qed.
