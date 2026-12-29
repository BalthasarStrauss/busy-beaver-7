(* BSIM7_11660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429394439038 ops=47496740 p=12 *)
Lemma bsim_11660_00 : halts (TM_from_str "1RB0LE_1RC0RG_0RD0RC_0LE1RC_1LF0RA_0LB1LE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496756). vm_cast_no_check (eq_refl (Some true)). Qed.
