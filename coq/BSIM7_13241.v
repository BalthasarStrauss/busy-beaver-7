(* BSIM7_13241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27731594493772 ops=36899542 p=9 *)
Lemma bsim_13241_00 : halts (TM_from_str "1RB---_1LC0RD_1LD1LA_1LE0LD_1RF0LC_0RG0RE_1RB1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36899558). vm_cast_no_check (eq_refl (Some true)). Qed.
