(* BSIM7_3327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198651761879966 ops=38038095 p=12 *)
Lemma bsim_3327_00 : halts (TM_from_str "1RB0RG_1LC1LD_1LE0RB_1LC0RF_1RD0LB_---1RA_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38038111). vm_cast_no_check (eq_refl (Some true)). Qed.
