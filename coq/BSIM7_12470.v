(* BSIM7_12470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3468804774803 ops=25662980 p=12 *)
Lemma bsim_12470_00 : halts (TM_from_str "1RB1LG_1LC1RB_1LE1LD_1LC0RD_0LF0LD_1RG---_1LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25662996). vm_cast_no_check (eq_refl (Some true)). Qed.
