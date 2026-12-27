(* BSIM7_4796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116653628881245 ops=25660349 p=12 *)
Lemma bsim_4796_00 : halts (TM_from_str "1RB1LC_1LA0RA_0LD1LF_1RE1RG_0LC---_0LB0LE_0RG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25660365). vm_cast_no_check (eq_refl (Some true)). Qed.
