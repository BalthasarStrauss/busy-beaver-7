(* BSIM7_7453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7585335590394 ops=22394149 p=12 *)
Lemma bsim_7453_00 : halts (TM_from_str "1RB1RC_0RC0LF_1LD0RA_0LA1LE_0LB0LG_1LE1RF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22394165). vm_cast_no_check (eq_refl (Some true)). Qed.
