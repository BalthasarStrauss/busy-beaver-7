(* BSIM7_1989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5063409267331 ops=8122684 p=12 *)
Lemma bsim_1989_00 : halts (TM_from_str "1RB0RE_1LC0RG_1RD0LC_1LE1RE_1LF1RA_1LG---_1LC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8122700). vm_cast_no_check (eq_refl (Some true)). Qed.
