(* BSIM7_15060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42998488200876 ops=24671326 p=12 *)
Lemma bsim_15060_00 : halts (TM_from_str "1RB1RE_1LC0RD_1LE0LD_1RC1RG_1RF0LE_0RA---_1RC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24671342). vm_cast_no_check (eq_refl (Some true)). Qed.
