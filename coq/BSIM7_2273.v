(* BSIM7_2273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71632529740313 ops=31815025 p=12 *)
Lemma bsim_2273_00 : halts (TM_from_str "1RB0RB_1RC1RA_1LD0LB_1LG1LE_1LA1LF_0LD1LF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31815041). vm_cast_no_check (eq_refl (Some true)). Qed.
