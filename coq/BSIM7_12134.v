(* BSIM7_12134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29591659100 ops=27224143 p=8 *)
Lemma bsim_12134_00 : halts (TM_from_str "1RB0RC_1LC1RD_1LD0LC_0RE1RF_1RA1RD_0RA0RG_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27224159). vm_cast_no_check (eq_refl (Some true)). Qed.
