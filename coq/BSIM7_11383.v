(* BSIM7_11383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34065663340803 ops=47149544 p=12 *)
Lemma bsim_11383_00 : halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LA1LF_1RB0RA_0RG1RF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47149560). vm_cast_no_check (eq_refl (Some true)). Qed.
