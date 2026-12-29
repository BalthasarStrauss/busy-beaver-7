(* BSIM7_13348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1301565902262 ops=25403706 p=12 *)
Lemma bsim_13348_00 : halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LA0LC_0LF0RC_0LB1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25403722). vm_cast_no_check (eq_refl (Some true)). Qed.
