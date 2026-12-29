(* BSIM7_12486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656112611804 ops=27139717 p=12 *)
Lemma bsim_12486_00 : halts (TM_from_str "1RB0RF_1LC0RC_0LE0LD_1RA0LB_0RD1LG_1RB1LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.
