(* BSIM7_5765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103910590907094 ops=25497546 p=12 *)
Lemma bsim_5765_00 : halts (TM_from_str "1RB0LA_1LC1RE_1RE1LD_1LA0LC_1RF1RC_0RG0RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25497562). vm_cast_no_check (eq_refl (Some true)). Qed.
