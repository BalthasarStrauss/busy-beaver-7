(* BSIM7_5293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16083949996840 ops=33402126 p=12 *)
Lemma bsim_5293_00 : halts (TM_from_str "1RB1RB_1RC0RC_1LD0RA_0LE0RE_1RB1LF_0LD0LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33402142). vm_cast_no_check (eq_refl (Some true)). Qed.
