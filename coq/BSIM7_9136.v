(* BSIM7_9136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30118988734 ops=29424527 p=12 *)
Lemma bsim_9136_00 : halts (TM_from_str "1RB0LB_1RC0LF_1RD0RF_0RE1RG_1LF1RC_0LA1LB_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29424543). vm_cast_no_check (eq_refl (Some true)). Qed.
