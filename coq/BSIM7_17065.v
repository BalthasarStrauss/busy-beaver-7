(* BSIM7_17065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36565928524316 ops=21347513 p=12 *)
Lemma bsim_17065_00 : halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE0LG_0RF1RD_1RA1LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21347529). vm_cast_no_check (eq_refl (Some true)). Qed.
