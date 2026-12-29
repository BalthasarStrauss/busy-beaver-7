(* BSIM7_4749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=370081735838179 ops=57601017 p=10 *)
Lemma bsim_4749_00 : halts (TM_from_str "1RB1LC_1RC1RE_1RD0LC_1LA0RA_0LG0RF_1LD1RG_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 57601033). vm_cast_no_check (eq_refl (Some true)). Qed.
