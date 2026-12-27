(* BSIM7_5312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87359768734 ops=34030965 p=12 *)
Lemma bsim_5312_00 : halts (TM_from_str "1RB1LG_1RC1RF_0LD0RE_---1LE_0LA0LB_0RB1LE_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34030981). vm_cast_no_check (eq_refl (Some true)). Qed.
