(* BSIM7_4396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64844082916 ops=21108296 p=12 *)
Lemma bsim_4396_00 : halts (TM_from_str "1RB1RD_1RC1LB_1LA1RF_0RG0RE_1LE0LB_0RD0RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21108312). vm_cast_no_check (eq_refl (Some true)). Qed.
