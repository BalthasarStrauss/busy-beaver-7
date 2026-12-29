(* BSIM7_2320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19205932725 ops=13953382 p=12 *)
Lemma bsim_2320_00 : halts (TM_from_str "1RB1RG_1LC---_1LD1LC_1LE1LG_1RF1LC_0LB0RE_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13953398). vm_cast_no_check (eq_refl (Some true)). Qed.
