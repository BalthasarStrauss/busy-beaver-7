(* BSIM7_10196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34025995666828 ops=42515978 p=8 *)
Lemma bsim_10196_00 : halts (TM_from_str "1RB1LC_1LA1RC_1LD0RC_1RB1LE_---0LF_0LG1LF_0LA1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42515994). vm_cast_no_check (eq_refl (Some true)). Qed.
