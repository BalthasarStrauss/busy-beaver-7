(* BSIM7_2463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13834033502 ops=16477301 p=12 *)
Lemma bsim_2463_00 : halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1LE_1LD0LF_1LA0LG_1RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 16477317). vm_cast_no_check (eq_refl (Some true)). Qed.
