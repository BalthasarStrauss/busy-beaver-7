(* BSIM7_2176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114932691322405 ops=30718266 p=12 *)
Lemma bsim_2176_00 : halts (TM_from_str "1RB0LD_1LC1RD_1RE1LA_1LD0LB_0RF0RE_0LA0RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718282). vm_cast_no_check (eq_refl (Some true)). Qed.
