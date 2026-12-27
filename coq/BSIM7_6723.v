(* BSIM7_6723.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57300925022286 ops=28816228 p=12 *)
Lemma bsim_6723_00 : halts (TM_from_str "1RB0LG_1LC0LE_0RD1LB_0RE1RE_0LA0RF_1RD0RB_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28816244). vm_cast_no_check (eq_refl (Some true)). Qed.
