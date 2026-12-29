(* BSIM7_15316.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6405997848353 ops=23131654 p=7 *)
Lemma bsim_15316_00 : halts (TM_from_str "1RB1RD_0RC0LE_1LD1RC_1LE1RG_1LB1RF_0LB0RF_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23131670). vm_cast_no_check (eq_refl (Some true)). Qed.
