(* BSIM7_3796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57778778200709 ops=22898680 p=12 *)
Lemma bsim_3796_00 : halts (TM_from_str "1RB1LA_1LC0RG_---1LD_0LE1LE_1LF0LA_0RA0RB_1RF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22898696). vm_cast_no_check (eq_refl (Some true)). Qed.
