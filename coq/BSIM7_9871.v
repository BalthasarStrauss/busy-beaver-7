(* BSIM7_9871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151998102238 ops=43219020 p=6 *)
Lemma bsim_9871_00 : halts (TM_from_str "1RB1LE_1RC0RG_1RD0RC_1LE1RF_1LB0LD_0RA0RE_---0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43219036). vm_cast_no_check (eq_refl (Some true)). Qed.
