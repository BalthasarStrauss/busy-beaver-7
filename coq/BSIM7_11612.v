(* BSIM7_11612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102834063157697 ops=38765633 p=7 *)
Lemma bsim_11612_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_0LD0RE_1RF1RG_1LA0RF_1RC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 38765649). vm_cast_no_check (eq_refl (Some true)). Qed.
