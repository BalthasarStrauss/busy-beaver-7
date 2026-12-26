(* BSIM7_1657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46443276553 ops=23122961 p=12 *)
Lemma bsim_1657_00 : halts (TM_from_str "1RB1LE_0RC1RB_1LD0RF_1LA1LC_0LD0LG_1RC0LA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23122977). vm_cast_no_check (eq_refl (Some true)). Qed.
