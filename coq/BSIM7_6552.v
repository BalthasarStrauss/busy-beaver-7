(* BSIM7_6552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17846873073 ops=29082876 p=6 *)
Lemma bsim_6552_00 : halts (TM_from_str "1RB---_0LC0RE_1LD1RC_1LE0LB_1LF0RF_0RG1LA_0LA1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29082892). vm_cast_no_check (eq_refl (Some true)). Qed.
