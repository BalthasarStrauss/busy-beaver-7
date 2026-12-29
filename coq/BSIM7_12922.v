(* BSIM7_12922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158490394953235 ops=40704793 p=8 *)
Lemma bsim_12922_00 : halts (TM_from_str "1RB0LA_0RC---_1LD0LG_1RE0LC_1RF0RD_1LC0RA_0LC0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40704809). vm_cast_no_check (eq_refl (Some true)). Qed.
