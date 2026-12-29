(* BSIM7_6619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=802987231742362 ops=143125435 p=12 *)
Lemma bsim_6619_00 : halts (TM_from_str "1RB0LC_1RC1RC_1LD---_1LE1LD_1RF0LD_0RA1RG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 143125451). vm_cast_no_check (eq_refl (Some true)). Qed.
