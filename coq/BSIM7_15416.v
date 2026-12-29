(* BSIM7_15416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23648608952336 ops=24134337 p=12 *)
Lemma bsim_15416_00 : halts (TM_from_str "1RB---_1RC0LF_1LD0LC_0RE0LC_1RF1LA_1LD1RG_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134353). vm_cast_no_check (eq_refl (Some true)). Qed.
