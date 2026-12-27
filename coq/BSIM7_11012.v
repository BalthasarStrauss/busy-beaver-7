(* BSIM7_11012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139610542818651 ops=20980971 p=12 *)
Lemma bsim_11012_00 : halts (TM_from_str "1RB0LA_0RC1RD_1LA1LF_0RE1RC_0LC0RB_0RA1RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20980987). vm_cast_no_check (eq_refl (Some true)). Qed.
