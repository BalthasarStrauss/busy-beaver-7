(* BSIM7_16565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19880114512251 ops=21374647 p=12 *)
Lemma bsim_16565_00 : halts (TM_from_str "1RB0RD_1LC---_1RE0LD_1RC1LG_1RF1LF_1RA0LA_0LC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21374663). vm_cast_no_check (eq_refl (Some true)). Qed.
