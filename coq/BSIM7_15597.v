(* BSIM7_15597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85944075070 ops=26731600 p=12 *)
Lemma bsim_15597_00 : halts (TM_from_str "1RB1RD_0LC1LG_1LD1LB_1LE0LF_1RF1RB_0RA1RF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26731616). vm_cast_no_check (eq_refl (Some true)). Qed.
