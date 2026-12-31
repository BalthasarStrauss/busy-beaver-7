(* BSIM7_17219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28787930910713 ops=20625782 p=12 *)
Lemma bsim_17219_00 : halts (TM_from_str "1RB1LB_1LC---_0LE0LD_1LE1RG_1RF0LA_1RD0RF_1LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20625798). vm_cast_no_check (eq_refl (Some true)). Qed.
