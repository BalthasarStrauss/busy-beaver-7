(* BSIM7_9524.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9524) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90955318985 ops=42627070 p=6 *)
Lemma bsim_9524_00 : halts (TM_from_str "1RB1RF_1LC1LF_0RD1LC_1RA0LE_0LC1RG_0RE1RD_0RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42627086). vm_cast_no_check (eq_refl (Some true)). Qed.
