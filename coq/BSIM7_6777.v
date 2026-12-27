(* BSIM7_6777.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6777) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98290309836 ops=38230898 p=12 *)
Lemma bsim_6777_00 : halts (TM_from_str "1RB0LB_1LC0RF_---1LD_1LE1LG_0RB0LA_1RB1RG_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38230914). vm_cast_no_check (eq_refl (Some true)). Qed.
