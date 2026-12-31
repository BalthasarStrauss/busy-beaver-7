(* BSIM7_16385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21105932030759 ops=21590887 p=12 *)
Lemma bsim_16385_00 : halts (TM_from_str "1RB---_1RC0LA_1LD0RB_0LA1LE_1LG1LF_1LD0LC_0LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21590903). vm_cast_no_check (eq_refl (Some true)). Qed.
