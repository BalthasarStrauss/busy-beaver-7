(* BSIM7_9325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70691057652749 ops=41771574 p=12 *)
Lemma bsim_9325_00 : halts (TM_from_str "1RB1LF_1LC0RA_---1LD_1LE0LG_1LA0LD_1RB0LB_1RG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41771590). vm_cast_no_check (eq_refl (Some true)). Qed.
