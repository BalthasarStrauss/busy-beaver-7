(* BSIM7_18265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94059754386 ops=20037822 p=12 *)
Lemma bsim_18265_00 : halts (TM_from_str "1RB0RF_0RC1RA_1RD---_1LE0RG_1LA1LD_0LA0LD_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20037838). vm_cast_no_check (eq_refl (Some true)). Qed.
