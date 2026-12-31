(* BSIM7_15883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34223496143285 ops=24478999 p=12 *)
Lemma bsim_15883_00 : halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RA0LA_1RG---_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24479015). vm_cast_no_check (eq_refl (Some true)). Qed.
