(* BSIM7_10213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=167770720540757 ops=43773276 p=12 *)
Lemma bsim_10213_00 : halts (TM_from_str "1RB1RA_1LC1RD_1RE0LD_0LC1RF_1RE0RA_0LE1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43773292). vm_cast_no_check (eq_refl (Some true)). Qed.
