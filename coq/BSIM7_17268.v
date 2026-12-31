(* BSIM7_17268.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17268) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=34874218207 ops=24190049 p=12 *)
Lemma bsim_17268_00 : ~ halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC1LF_---1LG_1LG1LD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 24190065). vm_cast_no_check (eq_refl (Some false)). Qed.
