(* BSIM7_16986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53104690568908 ops=21317398 p=12 *)
Lemma bsim_16986_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_1RF0RE_0LB1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21317414). vm_cast_no_check (eq_refl (Some true)). Qed.
