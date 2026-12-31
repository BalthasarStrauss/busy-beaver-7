(* BSIM7_18115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176990154 ops=21076089 p=12 *)
Lemma bsim_18115_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RG0RE_0RF0RC_---1LG_1RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076105). vm_cast_no_check (eq_refl (Some true)). Qed.
