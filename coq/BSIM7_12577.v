(* BSIM7_12577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43231201751 ops=40546558 p=11 *)
Lemma bsim_12577_00 : halts (TM_from_str "1RB0LA_0RC0LD_1RD0LE_0RE1RF_1LE1RA_0LB1RG_1RC---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 40546574). vm_cast_no_check (eq_refl (Some true)). Qed.
