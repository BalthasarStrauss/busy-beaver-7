(* BSIM7_15933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60780750425 ops=27756661 p=12 *)
Lemma bsim_15933_00 : halts (TM_from_str "1RB0RE_1RC1LA_1RD1RB_1LE1RG_---1LF_0LB1LE_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27756677). vm_cast_no_check (eq_refl (Some true)). Qed.
