(* BSIM7_5902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118276612819821 ops=36987728 p=12 *)
Lemma bsim_5902_00 : halts (TM_from_str "1RB---_1LC0LB_1RD0LB_0RG1RE_1RF0RA_0RC0RF_1RB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36987744). vm_cast_no_check (eq_refl (Some true)). Qed.
