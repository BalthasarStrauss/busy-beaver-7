(* BSIM7_6672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1171312372212016 ops=176770342 p=12 *)
Lemma bsim_6672_00 : halts (TM_from_str "1RB1RE_1RC1RG_1LD0RD_1RG0LE_1LC1LF_0LA---_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 176770358). vm_cast_no_check (eq_refl (Some true)). Qed.
