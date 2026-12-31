(* BSIM7_17385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8426250151881 ops=20568520 p=12 *)
Lemma bsim_17385_00 : halts (TM_from_str "1RB0RE_1RC0RF_0RD0LE_1LE1RA_1LC0LE_0RC0RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20568536). vm_cast_no_check (eq_refl (Some true)). Qed.
