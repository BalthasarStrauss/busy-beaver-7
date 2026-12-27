(* BSIM7_9192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62892448497443 ops=36662593 p=12 *)
Lemma bsim_9192_00 : halts (TM_from_str "1RB0RF_1LB1LC_0LD0LA_0LE1LC_1RF0LG_1RA1RC_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36662609). vm_cast_no_check (eq_refl (Some true)). Qed.
