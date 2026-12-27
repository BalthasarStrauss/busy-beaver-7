(* BSIM7_5769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41024266779895 ops=25708351 p=12 *)
Lemma bsim_5769_00 : halts (TM_from_str "1RB0RB_0LC---_1LF0RD_1RE1RC_0RC1RG_0LA0LF_1LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25708367). vm_cast_no_check (eq_refl (Some true)). Qed.
