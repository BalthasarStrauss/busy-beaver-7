(* BSIM7_1486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88303122517179 ops=24113904 p=12 *)
Lemma bsim_1486_00 : halts (TM_from_str "1RB---_0RC1RA_0RD0LD_1LE1RF_1LC0RB_1LF1RG_1RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24113920). vm_cast_no_check (eq_refl (Some true)). Qed.
