(* BSIM7_6639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12118087795 ops=164280218 p=8 *)
Lemma bsim_6639_00 : halts (TM_from_str "1RB0LG_1RC---_0RD1RF_1RE1LF_1LD0RC_1RG1LA_0RB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 164280234). vm_cast_no_check (eq_refl (Some true)). Qed.
