(* BSIM7_6057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=361670391472247 ops=37391763 p=12 *)
Lemma bsim_6057_00 : halts (TM_from_str "1RB0RB_1LC0RG_0LD0LB_1RD0RE_0RA0LF_1RG0LA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37391779). vm_cast_no_check (eq_refl (Some true)). Qed.
