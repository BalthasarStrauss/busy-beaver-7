(* BSIM7_12721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33961839120377 ops=33469372 p=10 *)
Lemma bsim_12721_00 : halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_---0LA_1LG1RF_1RE0RF_0RD0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33469388). vm_cast_no_check (eq_refl (Some true)). Qed.
