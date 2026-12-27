(* BSIM7_4883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368903570956 ops=22476467 p=10 *)
Lemma bsim_4883_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD1RF_0RE1RG_1LA---_0LD0RD_1LA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22476483). vm_cast_no_check (eq_refl (Some true)). Qed.
