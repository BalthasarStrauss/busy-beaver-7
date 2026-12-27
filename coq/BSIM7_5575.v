(* BSIM7_5575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44024257446439 ops=26227615 p=12 *)
Lemma bsim_5575_00 : halts (TM_from_str "1RB0RE_1RC---_1LD0RC_0LA0LE_1LC1LF_0LG1LE_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26227631). vm_cast_no_check (eq_refl (Some true)). Qed.
