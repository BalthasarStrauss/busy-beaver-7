(* BSIM7_3902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127581098005498 ops=21214540 p=12 *)
Lemma bsim_3902_00 : halts (TM_from_str "1RB0LA_1RC0RE_1LD1RF_---1LE_1LC1LA_1RA0RG_0RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21214556). vm_cast_no_check (eq_refl (Some true)). Qed.
