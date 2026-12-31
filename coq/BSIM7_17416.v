(* BSIM7_17416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39091910408 ops=23939670 p=6 *)
Lemma bsim_17416_00 : halts (TM_from_str "1RB1RD_1RC0RA_0LA1RB_1LE1RG_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23939686). vm_cast_no_check (eq_refl (Some true)). Qed.
