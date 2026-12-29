(* BSIM7_13595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6603745756815 ops=21451932 p=8 *)
Lemma bsim_13595_00 : halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1LE0LB_1RB0LF_1LG---_0LD0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21451948). vm_cast_no_check (eq_refl (Some true)). Qed.
