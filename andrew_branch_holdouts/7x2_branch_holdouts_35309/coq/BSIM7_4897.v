(* BSIM7_4897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173731037652 ops=65595629 p=6 *)
Lemma bsim_4897_00 : halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB1RF_0RF0RA_1RD0RG_1RF1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 65595645). vm_cast_no_check (eq_refl (Some true)). Qed.
