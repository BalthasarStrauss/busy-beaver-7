(* BSIM7_7542.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055911357582203 ops=385773978 p=12 *)
Lemma bsim_7542_00 : halts (TM_from_str "1RB0RG_0RC0RA_1RD0LA_1LE1RB_0RF0LE_0LD1LB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773994). vm_cast_no_check (eq_refl (Some true)). Qed.
