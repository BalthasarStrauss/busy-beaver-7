(* BSIM7_9474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113598155839 ops=42564285 p=12 *)
Lemma bsim_9474_00 : halts (TM_from_str "1RB1RF_1LC1LD_0RD1LB_0LB1RE_0RA0RB_1RA1RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42564301). vm_cast_no_check (eq_refl (Some true)). Qed.
