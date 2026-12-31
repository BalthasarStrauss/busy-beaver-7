(* BSIM7_16700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26056637264868 ops=22818945 p=12 *)
Lemma bsim_16700_00 : halts (TM_from_str "1RB1LF_1RC---_1RD1RG_0RE1RD_1LF0RG_0LA0LF_1LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22818961). vm_cast_no_check (eq_refl (Some true)). Qed.
