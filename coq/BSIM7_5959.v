(* BSIM7_5959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125402432807153 ops=26905642 p=12 *)
Lemma bsim_5959_00 : halts (TM_from_str "1RB0RA_1LC0RA_0RD1LB_1LA0LE_1LF---_0LC0LG_0LD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26905658). vm_cast_no_check (eq_refl (Some true)). Qed.
