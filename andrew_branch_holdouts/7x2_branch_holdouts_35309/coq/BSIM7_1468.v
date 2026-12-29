(* BSIM7_1468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17819366917 ops=2542888 p=12 *)
Lemma bsim_1468_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_0LF---_0LA1LG_1RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2542904). vm_cast_no_check (eq_refl (Some true)). Qed.
