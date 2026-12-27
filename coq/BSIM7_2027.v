(* BSIM7_2027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108056520444 ops=29157768 p=10 *)
Lemma bsim_2027_00 : halts (TM_from_str "1RB0LE_0LC1RF_---1LD_1LE0LB_1RD1LG_0RA0RG_0RF0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29157784). vm_cast_no_check (eq_refl (Some true)). Qed.
