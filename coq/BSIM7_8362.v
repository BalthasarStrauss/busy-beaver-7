(* BSIM7_8362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37191899213 ops=39283906 p=6 *)
Lemma bsim_8362_00 : halts (TM_from_str "1RB1RG_1RC0RD_0LD---_0RF1LE_0LD1LD_1RA0LE_0RF1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 39283922). vm_cast_no_check (eq_refl (Some true)). Qed.
