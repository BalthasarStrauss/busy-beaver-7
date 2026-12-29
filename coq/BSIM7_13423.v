(* BSIM7_13423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66522958253837 ops=35256516 p=10 *)
Lemma bsim_13423_00 : halts (TM_from_str "1RB0LC_1LA0LD_1LA0LC_0RF1RE_1RD---_1RG0LE_1RB0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35256532). vm_cast_no_check (eq_refl (Some true)). Qed.
