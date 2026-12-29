(* BSIM7_14213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7563424178685 ops=24607231 p=10 *)
Lemma bsim_14213_00 : halts (TM_from_str "1RB0LE_1LB0LC_1LD1LG_1RE0LA_---0RF_1RA1RG_1RF1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24607247). vm_cast_no_check (eq_refl (Some true)). Qed.
