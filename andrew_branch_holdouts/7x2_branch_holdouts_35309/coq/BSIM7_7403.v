(* BSIM7_7403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27436292311 ops=311602875 p=12 *)
Lemma bsim_7403_00 : halts (TM_from_str "1RB1LF_1LC0RD_1LA1LD_1LE0RA_0LB1LG_1LA0LC_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 311602891). vm_cast_no_check (eq_refl (Some true)). Qed.
