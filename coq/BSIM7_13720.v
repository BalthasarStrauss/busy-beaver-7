(* BSIM7_13720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34308117151 ops=20802829 p=6 *)
Lemma bsim_13720_00 : halts (TM_from_str "1RB0LE_1LC0RC_1RD0LC_1RE1RG_1LA0RF_1LE0RC_---0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20802845). vm_cast_no_check (eq_refl (Some true)). Qed.
