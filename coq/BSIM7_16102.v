(* BSIM7_16102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30923898228654 ops=20213886 p=12 *)
Lemma bsim_16102_00 : halts (TM_from_str "1RB0RF_0LC1RA_---1RD_1LE1LG_1LF0LD_1RA0LE_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20213902). vm_cast_no_check (eq_refl (Some true)). Qed.
