(* BSIM7_10217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429244200837 ops=43800646 p=12 *)
Lemma bsim_10217_00 : halts (TM_from_str "1RB0LG_0RC0RB_1RD1RB_0LE1LC_0LA1LF_1LE0RA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43800662). vm_cast_no_check (eq_refl (Some true)). Qed.
