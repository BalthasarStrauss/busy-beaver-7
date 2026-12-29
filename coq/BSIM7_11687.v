(* BSIM7_11687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139610743337402 ops=20980984 p=12 *)
Lemma bsim_11687_00 : halts (TM_from_str "1RB1RF_1LC0RB_0LA1LD_0LE1LA_0RA0LC_0LB1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20981000). vm_cast_no_check (eq_refl (Some true)). Qed.
