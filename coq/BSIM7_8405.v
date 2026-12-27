(* BSIM7_8405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=240496518002054 ops=39553706 p=12 *)
Lemma bsim_8405_00 : halts (TM_from_str "1RB1LC_0LA1RD_0RB0LC_0RE---_1RF1LE_1RC1RG_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39553722). vm_cast_no_check (eq_refl (Some true)). Qed.
