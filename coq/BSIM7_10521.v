(* BSIM7_10521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965067925579 ops=44808295 p=12 *)
Lemma bsim_10521_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_0LF---_0RG1LF_0LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44808311). vm_cast_no_check (eq_refl (Some true)). Qed.
