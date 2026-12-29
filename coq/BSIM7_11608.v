(* BSIM7_11608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106358363372 ops=37815285 p=12 *)
Lemma bsim_11608_00 : halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_1LE1RD_1LA1LE_1RG1LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37815301). vm_cast_no_check (eq_refl (Some true)). Qed.
