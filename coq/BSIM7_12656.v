(* BSIM7_12656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48770016696 ops=26100055 p=12 *)
Lemma bsim_12656_00 : halts (TM_from_str "1RB1LB_1RC0LB_0RD0RC_1LE0LA_1LD0RF_---0RG_0LD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26100071). vm_cast_no_check (eq_refl (Some true)). Qed.
