(* BSIM7_3728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139014381143784 ops=28613500 p=12 *)
Lemma bsim_3728_00 : halts (TM_from_str "1RB1RE_1RC0LD_1RD1RC_1LD0RA_1LF0RG_0LA0LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28613516). vm_cast_no_check (eq_refl (Some true)). Qed.
