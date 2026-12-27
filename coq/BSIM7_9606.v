(* BSIM7_9606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48646154564 ops=23653527 p=12 *)
Lemma bsim_9606_00 : halts (TM_from_str "1RB1RF_0LC1RF_1RA1RD_0LE0RB_---1LF_1RD1LG_1LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23653543). vm_cast_no_check (eq_refl (Some true)). Qed.
