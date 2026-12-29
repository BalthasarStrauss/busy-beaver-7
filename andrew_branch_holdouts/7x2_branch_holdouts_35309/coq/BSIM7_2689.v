(* BSIM7_2689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14771405680 ops=20280046 p=10 *)
Lemma bsim_2689_00 : halts (TM_from_str "1RB---_1LC1LB_1RF0RD_1LE1RD_1LE0LB_1LA1RG_0LB0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20280062). vm_cast_no_check (eq_refl (Some true)). Qed.
