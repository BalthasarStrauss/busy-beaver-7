(* BSIM7_5092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27131148985782 ops=22070066 p=12 *)
Lemma bsim_5092_00 : halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LA1LF_0RF1RC_0LC1RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22070082). vm_cast_no_check (eq_refl (Some true)). Qed.
