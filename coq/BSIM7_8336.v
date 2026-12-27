(* BSIM7_8336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29189666487965 ops=39125534 p=8 *)
Lemma bsim_8336_00 : halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA1RB_0RF1RE_0LA1RE_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.
