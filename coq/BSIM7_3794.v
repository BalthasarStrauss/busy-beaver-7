(* BSIM7_3794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57227810378813 ops=22888898 p=12 *)
Lemma bsim_3794_00 : halts (TM_from_str "1RB0LA_1LC1LF_1LD1LB_0LE1RA_0RF0LD_1RG---_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22888914). vm_cast_no_check (eq_refl (Some true)). Qed.
