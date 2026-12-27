(* BSIM7_8789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69086471211520 ops=40520855 p=12 *)
Lemma bsim_8789_00 : halts (TM_from_str "1RB0LA_1RC0LE_1RD1LG_1RE---_0RF1RE_1LG1RA_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40520871). vm_cast_no_check (eq_refl (Some true)). Qed.
