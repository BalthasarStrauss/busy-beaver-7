(* BSIM7_18034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18252891183 ops=21574494 p=7 *)
Lemma bsim_18034_00 : halts (TM_from_str "1RB0LC_1RC---_1LD1RF_1RA0LE_0LD1RC_1RC0RG_0RD1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21574510). vm_cast_no_check (eq_refl (Some true)). Qed.
