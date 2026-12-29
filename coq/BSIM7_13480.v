(* BSIM7_13480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30892976234130 ops=20965274 p=12 *)
Lemma bsim_13480_00 : halts (TM_from_str "1RB0LA_1LC0RF_1RD0LC_0RE1RD_0LB1RA_0RD0RG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20965290). vm_cast_no_check (eq_refl (Some true)). Qed.
