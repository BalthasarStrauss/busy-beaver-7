(* BSIM7_13703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40172300795820 ops=21086455 p=12 *)
Lemma bsim_13703_00 : halts (TM_from_str "1RB1LF_1LC1RE_0RA1LD_1LA1RD_0RG1RC_0LC0LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21086471). vm_cast_no_check (eq_refl (Some true)). Qed.
