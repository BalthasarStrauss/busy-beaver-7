(* BSIM7_11047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21509688396 ops=24302643 p=5 *)
Lemma bsim_11047_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LD1LC_1RA1LG_1LF1RF_1LA0LA_---0RB") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 24302659). vm_cast_no_check (eq_refl (Some true)). Qed.
