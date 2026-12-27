(* BSIM7_2348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8139637148981 ops=32692834 p=5 *)
Lemma bsim_2348_00 : halts (TM_from_str "1RB0LB_1RC1LC_1LA1RD_---1RE_0LA1RF_1RG0RF_0RA1LB") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 32692850). vm_cast_no_check (eq_refl (Some true)). Qed.
