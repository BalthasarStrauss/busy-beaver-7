(* BSIM7_2770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22346314927949 ops=33300839 p=12 *)
Lemma bsim_2770_00 : halts (TM_from_str "1RB1LD_1RC1RE_1LA0RB_1LG0LA_1RF1RB_1RA1LC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33300855). vm_cast_no_check (eq_refl (Some true)). Qed.
