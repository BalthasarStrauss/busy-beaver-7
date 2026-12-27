(* BSIM7_4074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119155232435724 ops=28613500 p=12 *)
Lemma bsim_4074_00 : halts (TM_from_str "1RB1RC_0LC0LF_1LG1RD_1RE---_1RF0LC_1LF0RA_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28613516). vm_cast_no_check (eq_refl (Some true)). Qed.
