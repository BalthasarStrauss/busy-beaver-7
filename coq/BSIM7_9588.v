(* BSIM7_9588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24123574046331 ops=22146974 p=12 *)
Lemma bsim_9588_00 : halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_1RA0RE_0RC1RG_1LA1LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22146990). vm_cast_no_check (eq_refl (Some true)). Qed.
