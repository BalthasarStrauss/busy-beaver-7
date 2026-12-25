(* BSIM7_1297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22022912662589 ops=21322712 p=12 *)
Lemma bsim_1297_00 : halts (TM_from_str "1RB1LF_0RC1RF_0RD1RD_0RE0RF_1LA1RG_1RE0LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21322728). vm_cast_no_check (eq_refl (Some true)). Qed.
