(* BSIM7_6207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58984986636460 ops=37695837 p=8 *)
Lemma bsim_6207_00 : halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_1LE0LB_1RB1LB_0LD1RG_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37695853). vm_cast_no_check (eq_refl (Some true)). Qed.
