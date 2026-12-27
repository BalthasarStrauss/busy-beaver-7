(* BSIM7_9216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173446827098704 ops=41010650 p=12 *)
Lemma bsim_9216_00 : halts (TM_from_str "1RB1LF_1RC1LE_1LD0RC_0LA1LB_0LC1RE_0LG1LD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41010666). vm_cast_no_check (eq_refl (Some true)). Qed.
