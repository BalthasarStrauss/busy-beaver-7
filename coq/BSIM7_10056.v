(* BSIM7_10056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81614141960936 ops=20671330 p=12 *)
Lemma bsim_10056_00 : halts (TM_from_str "1RB0LB_0RC1LD_1LA1LE_0LC1LB_1RF0LG_0LA0RF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20671346). vm_cast_no_check (eq_refl (Some true)). Qed.
