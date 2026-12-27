(* BSIM7_2152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24107474717307 ops=30450355 p=12 *)
Lemma bsim_2152_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LG1LD_1LE---_0RF0LB_1LA0LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30450371). vm_cast_no_check (eq_refl (Some true)). Qed.
