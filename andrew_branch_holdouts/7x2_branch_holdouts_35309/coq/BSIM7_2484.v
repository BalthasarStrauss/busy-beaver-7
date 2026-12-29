(* BSIM7_2484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906558415919 ops=17141418 p=12 *)
Lemma bsim_2484_00 : halts (TM_from_str "1RB0LF_1LC1RE_0RD0LC_0LB1LA_0RA0RF_1RE1RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141434). vm_cast_no_check (eq_refl (Some true)). Qed.
