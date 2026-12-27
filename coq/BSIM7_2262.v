(* BSIM7_2262.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311940344461 ops=31643021 p=12 *)
Lemma bsim_2262_00 : halts (TM_from_str "1RB0RG_0RC1RB_1LD1RA_0LE0LD_1RF1LD_0RB1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31643037). vm_cast_no_check (eq_refl (Some true)). Qed.
