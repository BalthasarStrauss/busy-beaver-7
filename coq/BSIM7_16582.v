(* BSIM7_16582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92412301119446 ops=22312691 p=12 *)
Lemma bsim_16582_00 : halts (TM_from_str "1RB1LF_0RC0RG_0RD1RC_1RE0LA_1LE1RA_0LA1RD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22312707). vm_cast_no_check (eq_refl (Some true)). Qed.
