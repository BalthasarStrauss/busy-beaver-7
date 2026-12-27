(* BSIM7_8320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43512514327882 ops=39125534 p=8 *)
Lemma bsim_8320_00 : halts (TM_from_str "1RB1LF_0LC1RE_1LA0RD_1LB1RE_0RD1LG_1LG0LA_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.
