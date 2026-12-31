(* BSIM7_18789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301675596272 ops=24883587 p=12 *)
Lemma bsim_18789_00 : halts (TM_from_str "1RB0RE_1LC1RG_1RD0LB_0LF0LA_1RC0RE_0RA1RF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.
