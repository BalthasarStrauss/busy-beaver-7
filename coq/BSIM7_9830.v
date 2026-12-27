(* BSIM7_9830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=572598088053160 ops=43077013 p=12 *)
Lemma bsim_9830_00 : halts (TM_from_str "1RB1LE_1RC0RD_1LD---_1LG0RE_1LG0RF_1RD0RA_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43077029). vm_cast_no_check (eq_refl (Some true)). Qed.
