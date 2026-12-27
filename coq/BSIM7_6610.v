(* BSIM7_6610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84468843136 ops=35886492 p=12 *)
Lemma bsim_6610_00 : halts (TM_from_str "1RB1RA_0LC---_1LE1LD_1LC1RF_1RA1LG_0RD0LD_0LF1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35886508). vm_cast_no_check (eq_refl (Some true)). Qed.
