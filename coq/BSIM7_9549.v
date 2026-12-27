(* BSIM7_9549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=188734116493754 ops=42647841 p=12 *)
Lemma bsim_9549_00 : halts (TM_from_str "1RB---_1RC1LG_0RD0RE_1LB0LD_1RF0RB_1RG0RA_1LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42647857). vm_cast_no_check (eq_refl (Some true)). Qed.
