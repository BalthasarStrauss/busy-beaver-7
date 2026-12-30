(* BSIM7_772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23641241956 ops=359773174 p=12 *)
Lemma bsim_772_00 : halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC0RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 359773190). vm_cast_no_check (eq_refl (Some true)). Qed.
