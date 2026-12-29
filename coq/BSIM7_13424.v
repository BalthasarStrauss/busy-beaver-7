(* BSIM7_13424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26956034278114 ops=35311223 p=12 *)
Lemma bsim_13424_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0LB_---1LE_1LF1LE_1LB0LG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35311239). vm_cast_no_check (eq_refl (Some true)). Qed.
