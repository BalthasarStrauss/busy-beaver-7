(* BSIM7_11569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17959627025894 ops=31040425 p=12 *)
Lemma bsim_11569_00 : halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_1RE0LD_1LA0RE_0RA1RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31040441). vm_cast_no_check (eq_refl (Some true)). Qed.
