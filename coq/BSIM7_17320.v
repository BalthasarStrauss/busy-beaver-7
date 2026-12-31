(* BSIM7_17320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1994669541931 ops=21062772 p=7 *)
Lemma bsim_17320_00 : halts (TM_from_str "1RB1RC_1LC0RE_1LA1LD_0RB0LD_---1RF_1RD0RG_1LC0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21062788). vm_cast_no_check (eq_refl (Some true)). Qed.
