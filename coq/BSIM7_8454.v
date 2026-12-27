(* BSIM7_8454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32958056338 ops=39913622 p=12 *)
Lemma bsim_8454_00 : halts (TM_from_str "1RB0LG_0RC0RF_0LD1RG_1LE1LF_1LF1RD_0RA0LB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39913638). vm_cast_no_check (eq_refl (Some true)). Qed.
