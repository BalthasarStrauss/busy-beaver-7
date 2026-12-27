(* BSIM7_2599.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21337004855037 ops=28698949 p=12 *)
Lemma bsim_2599_00 : halts (TM_from_str "1RB1LD_0LC1RF_1LA0LD_1LE0LE_1LC1LG_0RA0RF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28698965). vm_cast_no_check (eq_refl (Some true)). Qed.
