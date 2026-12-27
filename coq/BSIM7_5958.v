(* BSIM7_5958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35921441615997 ops=26899542 p=12 *)
Lemma bsim_5958_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LF1LE_1LC---_0LA1LD_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26899558). vm_cast_no_check (eq_refl (Some true)). Qed.
