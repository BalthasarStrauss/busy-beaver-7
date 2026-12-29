(* BSIM7_050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 50) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58328023401 ops=1821257 p=12 *)
Lemma bsim_050_00 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE0LG_1LF1LE_1RA0LE_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1821273). vm_cast_no_check (eq_refl (Some true)). Qed.
