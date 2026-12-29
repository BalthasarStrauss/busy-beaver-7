(* BSIM7_3633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37370920365 ops=32412975 p=12 *)
Lemma bsim_3633_00 : halts (TM_from_str "1RB---_1LC1RB_0LB0LD_1RE1LD_1RB1RF_1RG0RB_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412991). vm_cast_no_check (eq_refl (Some true)). Qed.
