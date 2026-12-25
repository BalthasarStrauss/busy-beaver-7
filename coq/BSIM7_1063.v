(* BSIM7_1063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=231546586622 ops=97118154 p=12 *)
Lemma bsim_1063_00 : halts (TM_from_str "1RB0RA_1RC1RA_1RD0RF_0LE1LB_1LF1LE_0RG0LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 97118170). vm_cast_no_check (eq_refl (Some true)). Qed.
