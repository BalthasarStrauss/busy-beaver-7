(* BSIM7_10654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109498161152880 ops=35883786 p=12 *)
Lemma bsim_10654_00 : halts (TM_from_str "1RB0LF_1LC0RB_1RF0LD_1LE0LE_1RB1LG_---1RB_1LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35883802). vm_cast_no_check (eq_refl (Some true)). Qed.
