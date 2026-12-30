(* BSIM7_773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23641242892 ops=359773186 p=12 *)
Lemma bsim_773_00 : halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC0RF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 359773202). vm_cast_no_check (eq_refl (Some true)). Qed.
