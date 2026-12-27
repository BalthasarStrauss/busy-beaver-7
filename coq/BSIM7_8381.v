(* BSIM7_8381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106177859591 ops=39389073 p=12 *)
Lemma bsim_8381_00 : halts (TM_from_str "1RB0LF_1RC1LA_1LD1LE_---1LC_0LA0RF_1LG1RB_1RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39389089). vm_cast_no_check (eq_refl (Some true)). Qed.
