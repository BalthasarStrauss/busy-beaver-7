(* BSIM7_6408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30470003885871 ops=23804639 p=12 *)
Lemma bsim_6408_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD0RD_1RA1LB_1LF0RD_1RG0LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23804655). vm_cast_no_check (eq_refl (Some true)). Qed.
