(* BSIM7_5307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40845332782785 ops=33837270 p=12 *)
Lemma bsim_5307_00 : halts (TM_from_str "1RB0LF_1RC0RG_0LD1RB_1LF1RE_0RF---_1LA0LF_1RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33837286). vm_cast_no_check (eq_refl (Some true)). Qed.
