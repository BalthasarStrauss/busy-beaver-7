(* BSIM7_6154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36286937918534 ops=30319144 p=12 *)
Lemma bsim_6154_00 : halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_0RF1RE_1RE0RC_1RB1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30319160). vm_cast_no_check (eq_refl (Some true)). Qed.
