(* BSIM7_7490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19527762796438 ops=23069318 p=12 *)
Lemma bsim_7490_00 : halts (TM_from_str "1RB1RC_0RC0RE_1LD0LD_1LA0LC_0RF0RD_1RC1RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23069334). vm_cast_no_check (eq_refl (Some true)). Qed.
