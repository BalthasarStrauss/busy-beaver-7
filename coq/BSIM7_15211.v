(* BSIM7_15211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20129079730120 ops=21310478 p=12 *)
Lemma bsim_15211_00 : halts (TM_from_str "1RB0RG_1LC1RA_0RB1RD_1RF0LE_1LD1LE_---0RA_0RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21310494). vm_cast_no_check (eq_refl (Some true)). Qed.
