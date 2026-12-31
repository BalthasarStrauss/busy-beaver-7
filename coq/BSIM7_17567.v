(* BSIM7_17567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39414291867659 ops=24775093 p=12 *)
Lemma bsim_17567_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RE0LD_1LE---_1LA0LF_1LG1RD_1RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24775109). vm_cast_no_check (eq_refl (Some true)). Qed.
