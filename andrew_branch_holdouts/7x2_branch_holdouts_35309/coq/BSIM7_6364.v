(* BSIM7_6364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26125900304 ops=115857578 p=2 *)
Lemma bsim_6364_00 : halts (TM_from_str "1RB0LD_1RC0RF_1RD0RB_1LE0RC_0LA0LD_1RG---_0LF1LD") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 115857594). vm_cast_no_check (eq_refl (Some true)). Qed.
