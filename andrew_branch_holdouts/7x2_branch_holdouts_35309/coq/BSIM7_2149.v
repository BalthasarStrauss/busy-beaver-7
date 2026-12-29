(* BSIM7_2149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5883930625627 ops=9572024 p=12 *)
Lemma bsim_2149_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_1LA0RF_1RG---_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 9572040). vm_cast_no_check (eq_refl (Some true)). Qed.
