(* BSIM7_15268.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15268) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46912510100207 ops=26330273 p=12 *)
Lemma bsim_15268_00 : halts (TM_from_str "1RB0LC_1RC1LA_0RD1RG_1LE0RF_1LF---_1LB0LA_0RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26330289). vm_cast_no_check (eq_refl (Some true)). Qed.
