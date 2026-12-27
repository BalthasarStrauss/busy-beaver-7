(* BSIM7_5280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40202061820108 ops=31703302 p=12 *)
Lemma bsim_5280_00 : halts (TM_from_str "1RB0LE_0LC0RE_1LA1LD_0LB1RA_1RF1LG_1LB0RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31703318). vm_cast_no_check (eq_refl (Some true)). Qed.
