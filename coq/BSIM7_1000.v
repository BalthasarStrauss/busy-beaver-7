(* BSIM7_1000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83088980922 ops=35726706 p=4 *)
Lemma bsim_1000_00 : halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_0RE1LF_0RB---_1RG1RA_1LA0LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35726722). vm_cast_no_check (eq_refl (Some true)). Qed.
