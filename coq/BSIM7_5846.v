(* BSIM7_5846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65868903593534 ops=36081606 p=12 *)
Lemma bsim_5846_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LD0LC_1RD1RE_0RF0LB_1LB1RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36081622). vm_cast_no_check (eq_refl (Some true)). Qed.
