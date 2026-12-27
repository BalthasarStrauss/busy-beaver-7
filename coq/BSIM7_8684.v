(* BSIM7_8684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84828348009 ops=40360561 p=12 *)
Lemma bsim_8684_00 : halts (TM_from_str "1RB0LC_0LC1RE_---1RD_0RE0LA_1LF1RB_0LG0LD_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40360577). vm_cast_no_check (eq_refl (Some true)). Qed.
