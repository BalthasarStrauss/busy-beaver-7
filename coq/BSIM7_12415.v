(* BSIM7_12415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42720895519668 ops=40469123 p=12 *)
Lemma bsim_12415_00 : halts (TM_from_str "1RB---_0RC1RF_1LD0RC_0LE1LD_1RA0LD_0RG0RE_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40469139). vm_cast_no_check (eq_refl (Some true)). Qed.
