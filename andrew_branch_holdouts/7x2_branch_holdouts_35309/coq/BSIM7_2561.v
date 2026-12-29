(* BSIM7_2561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23394165558895 ops=17402503 p=12 *)
Lemma bsim_2561_00 : halts (TM_from_str "1RB---_1LC0RB_1RD0LD_1LE1RB_1LF0LG_1LB1RD_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17402519). vm_cast_no_check (eq_refl (Some true)). Qed.
