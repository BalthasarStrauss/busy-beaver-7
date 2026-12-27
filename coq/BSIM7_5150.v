(* BSIM7_5150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=647790820204 ops=28451542 p=8 *)
Lemma bsim_5150_00 : halts (TM_from_str "1RB0LA_1LC1RD_0RC1LA_1RE1LD_1LA0RF_0RG0RB_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28451558). vm_cast_no_check (eq_refl (Some true)). Qed.
