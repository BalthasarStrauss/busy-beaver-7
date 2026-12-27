(* BSIM7_5455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111541599284183 ops=34113024 p=7 *)
Lemma bsim_5455_00 : halts (TM_from_str "1RB1LB_0LC1RD_0RF0RD_0LE0LD_0RB1RF_1RG---_1LA0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.
