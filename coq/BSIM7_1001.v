(* BSIM7_1001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80195876221344 ops=35883514 p=8 *)
Lemma bsim_1001_00 : halts (TM_from_str "1RB0LC_0RC1RF_1LD1RE_0LA0LD_1RA1RE_0RA1RG_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35883530). vm_cast_no_check (eq_refl (Some true)). Qed.
