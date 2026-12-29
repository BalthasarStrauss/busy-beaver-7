(* BSIM7_15017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86555123550 ops=20327137 p=12 *)
Lemma bsim_15017_00 : halts (TM_from_str "1RB0RF_1LC0RE_0LE1LD_1LC1RG_0RA0LF_1RE0LD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20327153). vm_cast_no_check (eq_refl (Some true)). Qed.
