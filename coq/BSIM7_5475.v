(* BSIM7_5475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37579970115 ops=34774496 p=8 *)
Lemma bsim_5475_00 : halts (TM_from_str "1RB---_1RC0RD_1LD0RE_0LG0LC_1RF0RE_1RG0RB_0RA1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34774512). vm_cast_no_check (eq_refl (Some true)). Qed.
