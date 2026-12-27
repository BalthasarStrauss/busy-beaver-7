(* BSIM7_2854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368816884300 ops=35790966 p=12 *)
Lemma bsim_2854_00 : halts (TM_from_str "1RB1LA_0RC0RE_1LD1RC_0LA1LD_1RF1LE_---1RG_1RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35790982). vm_cast_no_check (eq_refl (Some true)). Qed.
