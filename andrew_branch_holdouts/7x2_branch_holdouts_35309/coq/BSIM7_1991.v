(* BSIM7_1991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5063409267693 ops=8122688 p=12 *)
Lemma bsim_1991_00 : halts (TM_from_str "1RB0RE_1LC0RG_1RD0LC_1LE1RE_1LF1RA_1LG---_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8122704). vm_cast_no_check (eq_refl (Some true)). Qed.
