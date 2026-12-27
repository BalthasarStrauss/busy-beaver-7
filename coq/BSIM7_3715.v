(* BSIM7_3715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18437780137315 ops=27285965 p=7 *)
Lemma bsim_3715_00 : halts (TM_from_str "1RB0LG_0RC1RE_1RD1LA_1LE0RD_0LF1LD_0LA0LB_1LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27285981). vm_cast_no_check (eq_refl (Some true)). Qed.
