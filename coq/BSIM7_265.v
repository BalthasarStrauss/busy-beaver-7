(* BSIM7_265.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63156929240 ops=31002133 p=12 *)
Lemma bsim_265_00 : halts (TM_from_str "1RB1LD_1LC0LD_---1RA_1RE1LE_0LF1RG_0RG1LB_1RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002149). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=431632317760 ops=69146810 p=12 *)
Lemma bsim_265_01 : halts (TM_from_str "1RB1LD_1RC0RE_1LA0LB_0LA0LB_0RF1RA_1RG1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69146826). vm_cast_no_check (eq_refl (Some true)). Qed.
