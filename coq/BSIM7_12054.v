(* BSIM7_12054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128669936471007 ops=35888781 p=12 *)
Lemma bsim_12054_00 : halts (TM_from_str "1RB0LF_1RC1LE_1LD0RA_---1LE_1LG0LA_0LD1RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
