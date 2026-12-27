(* BSIM7_8999.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122239000427 ops=41329079 p=6 *)
Lemma bsim_8999_00 : halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0RE0RG_1LA1RF_0RA---_1RD0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41329095). vm_cast_no_check (eq_refl (Some true)). Qed.
