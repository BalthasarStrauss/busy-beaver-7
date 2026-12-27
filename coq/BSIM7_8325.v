(* BSIM7_8325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54571939270108 ops=39125534 p=8 *)
Lemma bsim_8325_00 : halts (TM_from_str "1RB1LF_1LC1RE_0RF0LD_1LA0RB_0RB1RE_1LG0LA_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.
