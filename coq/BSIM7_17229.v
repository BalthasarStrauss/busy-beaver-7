(* BSIM7_17229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71432072945247 ops=21708454 p=12 *)
Lemma bsim_17229_00 : halts (TM_from_str "1RB0LA_0RC1RC_1LD0RG_1RE0LG_---1LF_0RB0RD_1LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21708470). vm_cast_no_check (eq_refl (Some true)). Qed.
