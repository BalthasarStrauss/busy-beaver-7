(* BSIM7_8525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=991366019476 ops=21082791 p=9 *)
Lemma bsim_8525_00 : halts (TM_from_str "1RB0LE_1RC0RF_0LD1RF_1LE1LD_0RB0LA_---1RG_1RB0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21082807). vm_cast_no_check (eq_refl (Some true)). Qed.
