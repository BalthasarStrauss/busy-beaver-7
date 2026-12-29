(* BSIM7_15446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85174525998 ops=26542706 p=12 *)
Lemma bsim_15446_00 : halts (TM_from_str "1RB0RC_0LC0RA_1RG0RD_1LE1RF_0LF---_1LA0RG_0LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26542722). vm_cast_no_check (eq_refl (Some true)). Qed.
