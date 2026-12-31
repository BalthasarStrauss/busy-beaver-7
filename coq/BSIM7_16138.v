(* BSIM7_16138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63184924315818 ops=20383127 p=7 *)
Lemma bsim_16138_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_0LA0LC_0RF0RG_0RB---_1RB0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20383143). vm_cast_no_check (eq_refl (Some true)). Qed.
