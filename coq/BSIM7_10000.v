(* BSIM7_10000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286555251076 ops=43740786 p=12 *)
Lemma bsim_10000_00 : halts (TM_from_str "1RB0RF_1LC0RB_1LF0RD_0RF1LE_0LD0LE_1LG1RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
