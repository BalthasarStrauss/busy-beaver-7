(* BSIM7_16291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25741856374133 ops=21126451 p=12 *)
Lemma bsim_16291_00 : halts (TM_from_str "1RB1LE_1RC1LG_1RD1LE_1LA0RF_0LB1LA_0RD1RF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21126467). vm_cast_no_check (eq_refl (Some true)). Qed.
