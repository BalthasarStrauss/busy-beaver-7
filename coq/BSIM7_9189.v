(* BSIM7_9189.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65997819349263 ops=36461517 p=12 *)
Lemma bsim_9189_00 : halts (TM_from_str "1RB0LB_1RC0RE_1LD1RC_1LA0LD_1RF1RG_0RF0RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36461533). vm_cast_no_check (eq_refl (Some true)). Qed.
