(* BSIM7_3454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150219309986599 ops=39364663 p=10 *)
Lemma bsim_3454_00 : halts (TM_from_str "1RB1LF_1RC0LA_1LD0RG_1RE0LD_1LA0RA_1RE1RD_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39364679). vm_cast_no_check (eq_refl (Some true)). Qed.
