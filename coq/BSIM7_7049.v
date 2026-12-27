(* BSIM7_7049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25866581328 ops=34950101 p=12 *)
Lemma bsim_7049_00 : halts (TM_from_str "1RB0RC_1RC1RA_1LD1RC_0RB1LE_1LF0LD_0LC1LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34950117). vm_cast_no_check (eq_refl (Some true)). Qed.
