(* BSIM7_4813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51667309861927 ops=28011327 p=10 *)
Lemma bsim_4813_00 : halts (TM_from_str "1RB0LE_1RC0RA_1LD1RE_1LA0LD_0RF0LD_1LA0RG_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28011343). vm_cast_no_check (eq_refl (Some true)). Qed.
