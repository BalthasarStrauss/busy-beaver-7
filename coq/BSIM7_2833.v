(* BSIM7_2833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104339330800302 ops=35590994 p=9 *)
Lemma bsim_2833_00 : halts (TM_from_str "1RB0RF_0RC0LA_1LD0LE_1LE0RB_1RA0LC_1RD0RG_1RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35591010). vm_cast_no_check (eq_refl (Some true)). Qed.
