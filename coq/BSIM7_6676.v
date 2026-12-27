(* BSIM7_6676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20524217052622 ops=22543036 p=12 *)
Lemma bsim_6676_00 : halts (TM_from_str "1RB1LB_1RC0RF_1LD1RE_0LE0LD_1RF1RC_0LA1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22543052). vm_cast_no_check (eq_refl (Some true)). Qed.
