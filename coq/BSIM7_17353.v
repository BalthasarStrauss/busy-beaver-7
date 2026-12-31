(* BSIM7_17353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78698959669883 ops=23973976 p=12 *)
Lemma bsim_17353_00 : halts (TM_from_str "1RB0RF_1LC0LG_1RG0RD_---1RE_1RF0LE_1RC1LE_1LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23973992). vm_cast_no_check (eq_refl (Some true)). Qed.
