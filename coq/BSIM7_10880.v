(* BSIM7_10880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169339029852365 ops=45858906 p=12 *)
Lemma bsim_10880_00 : halts (TM_from_str "1RB0LF_1RC0RB_1LD0LE_0LB1LE_0LA0RA_0RD1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45858922). vm_cast_no_check (eq_refl (Some true)). Qed.
