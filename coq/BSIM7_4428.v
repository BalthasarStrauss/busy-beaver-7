(* BSIM7_4428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24965794964411 ops=24704290 p=12 *)
Lemma bsim_4428_00 : halts (TM_from_str "1RB0LA_0LC1RD_---1LA_0RE0LE_1RF1LG_1LA0RF_1RG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24704306). vm_cast_no_check (eq_refl (Some true)). Qed.
