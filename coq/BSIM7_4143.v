(* BSIM7_4143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89894642719 ops=35872019 p=12 *)
Lemma bsim_4143_00 : halts (TM_from_str "1RB1LC_1RC0LG_1RD0LF_0LE0RB_1RF1LE_---1RA_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35872035). vm_cast_no_check (eq_refl (Some true)). Qed.
