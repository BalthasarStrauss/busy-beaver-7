(* BSIM7_12051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21440103197724 ops=35137335 p=12 *)
Lemma bsim_12051_00 : halts (TM_from_str "1RB1RG_1LC0LF_1RD0LB_1RE1RD_0RF1RA_0LA0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35137351). vm_cast_no_check (eq_refl (Some true)). Qed.
