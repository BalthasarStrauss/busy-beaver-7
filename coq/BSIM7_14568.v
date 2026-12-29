(* BSIM7_14568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11870083478412 ops=20058146 p=12 *)
Lemma bsim_14568_00 : halts (TM_from_str "1RB1RF_1LC1RA_1LF0LD_0LE0LG_1LC---_1RB0RF_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20058162). vm_cast_no_check (eq_refl (Some true)). Qed.
