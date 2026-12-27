(* BSIM7_7834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79713672438 ops=32056753 p=6 *)
Lemma bsim_7834_00 : halts (TM_from_str "1RB0RG_1RC0LE_1LD1RB_0RE0LD_0LC1RF_0RA---_0LF0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32056769). vm_cast_no_check (eq_refl (Some true)). Qed.
