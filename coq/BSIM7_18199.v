(* BSIM7_18199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57287741549132 ops=21918767 p=12 *)
Lemma bsim_18199_00 : halts (TM_from_str "1RB---_0LC0LD_1LG1LA_1LB1LE_1RF1LC_0RD0RF_1LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21918783). vm_cast_no_check (eq_refl (Some true)). Qed.
