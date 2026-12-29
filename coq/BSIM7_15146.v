(* BSIM7_15146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9429906151598 ops=24224623 p=4 *)
Lemma bsim_15146_00 : halts (TM_from_str "1RB0RC_0LC1LC_1RD1LB_1RA0RE_1RD1LF_0RF0LG_1LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24224639). vm_cast_no_check (eq_refl (Some true)). Qed.
