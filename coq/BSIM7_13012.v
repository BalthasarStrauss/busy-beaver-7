(* BSIM7_13012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50509474584591 ops=26748098 p=12 *)
Lemma bsim_13012_00 : halts (TM_from_str "1RB0RC_1RC0LD_1LB1RE_1LB0LD_1RF1RA_0RB0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26748114). vm_cast_no_check (eq_refl (Some true)). Qed.
