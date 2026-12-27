(* BSIM7_10529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29082912575938 ops=20262334 p=12 *)
Lemma bsim_10529_00 : halts (TM_from_str "1RB---_1RC0LD_1LB0RF_0LE1RC_1LC1LA_0LA1RG_0RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20262350). vm_cast_no_check (eq_refl (Some true)). Qed.
