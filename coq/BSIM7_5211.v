(* BSIM7_5211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72465858406 ops=22234274 p=12 *)
Lemma bsim_5211_00 : halts (TM_from_str "1RB---_1RC0RD_0LD0RD_0LA1LE_0LF1LD_1LB0LG_1RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22234290). vm_cast_no_check (eq_refl (Some true)). Qed.
