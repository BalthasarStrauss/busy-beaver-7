(* BSIM7_6050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51785360756101 ops=37294348 p=12 *)
Lemma bsim_6050_00 : halts (TM_from_str "1RB0LE_1LC0RG_1LE0LD_0RB0RD_1LF0LB_1LA1LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37294364). vm_cast_no_check (eq_refl (Some true)). Qed.
