(* BSIM7_10292.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50464342326133 ops=43922074 p=10 *)
Lemma bsim_10292_00 : halts (TM_from_str "1RB0LB_1LC1RD_1LA1LB_0RA0RE_0RG1RF_0RB1LD_---1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43922090). vm_cast_no_check (eq_refl (Some true)). Qed.
