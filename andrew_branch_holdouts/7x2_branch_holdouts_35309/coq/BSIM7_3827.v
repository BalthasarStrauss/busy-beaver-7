(* BSIM7_3827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44449980284982 ops=32560304 p=12 *)
Lemma bsim_3827_00 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0LD_0RB0RF_---0LC_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32560320). vm_cast_no_check (eq_refl (Some true)). Qed.
