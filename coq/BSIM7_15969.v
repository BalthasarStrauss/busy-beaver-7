(* BSIM7_15969.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173184101790109 ops=21393007 p=12 *)
Lemma bsim_15969_00 : halts (TM_from_str "1RB1LF_1LC0RA_0RE1LD_0LC0LA_1LB1RE_0RG0LG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21393023). vm_cast_no_check (eq_refl (Some true)). Qed.
