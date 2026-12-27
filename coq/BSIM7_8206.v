(* BSIM7_8206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79662294055 ops=38388318 p=12 *)
Lemma bsim_8206_00 : halts (TM_from_str "1RB0RG_0LC1RA_0RE1LD_1LC1LE_0LD1RF_0RB0RD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38388334). vm_cast_no_check (eq_refl (Some true)). Qed.
