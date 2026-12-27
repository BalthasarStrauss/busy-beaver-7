(* BSIM7_3530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119413206308 ops=28692611 p=9 *)
Lemma bsim_3530_00 : halts (TM_from_str "1RB1LD_1RC0RG_0LD0LE_1LA1LC_1LF0LD_1LG---_1LD0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28692627). vm_cast_no_check (eq_refl (Some true)). Qed.
