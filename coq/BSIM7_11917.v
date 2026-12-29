(* BSIM7_11917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26388713250995 ops=35127954 p=12 *)
Lemma bsim_11917_00 : halts (TM_from_str "1RB0RD_1RC---_1LD0RG_1LE1RA_1LF1LD_1LB0LG_0RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35127970). vm_cast_no_check (eq_refl (Some true)). Qed.
