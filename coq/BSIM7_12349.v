(* BSIM7_12349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9479418506393 ops=32431596 p=10 *)
Lemma bsim_12349_00 : halts (TM_from_str "1RB1LA_1RC0RF_1LD1RA_0RE0LD_1LC1LB_0RG0RC_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32431612). vm_cast_no_check (eq_refl (Some true)). Qed.
