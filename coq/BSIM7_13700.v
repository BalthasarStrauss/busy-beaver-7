(* BSIM7_13700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64726239037 ops=21075994 p=12 *)
Lemma bsim_13700_00 : halts (TM_from_str "1RB1LE_1LC1LF_---0RD_1LA1RD_1LA0LB_0RF0LG_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
