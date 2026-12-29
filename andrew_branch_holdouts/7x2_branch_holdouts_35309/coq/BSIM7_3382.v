(* BSIM7_3382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76621880119056 ops=30283344 p=12 *)
Lemma bsim_3382_00 : halts (TM_from_str "1RB---_1RC1RG_1LD0RE_1LB0LD_0RF1RA_0LA0LC_1RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30283360). vm_cast_no_check (eq_refl (Some true)). Qed.
