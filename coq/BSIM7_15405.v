(* BSIM7_15405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59188874153 ops=23135801 p=12 *)
Lemma bsim_15405_00 : halts (TM_from_str "1RB1LF_1RC0RA_1LD1RB_0RB1LE_---1LD_0LG0LE_1LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23135817). vm_cast_no_check (eq_refl (Some true)). Qed.
