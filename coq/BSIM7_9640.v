(* BSIM7_9640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79164862369587 ops=26935402 p=12 *)
Lemma bsim_9640_00 : halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_1RB0LC_1RB0RF_1LB1RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26935418). vm_cast_no_check (eq_refl (Some true)). Qed.
