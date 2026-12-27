(* BSIM7_4212.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58724687912064 ops=27399766 p=12 *)
Lemma bsim_4212_00 : halts (TM_from_str "1RB1RF_0LC1RE_1RD1LC_1RA1LB_1RG0LD_1RA0RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27399782). vm_cast_no_check (eq_refl (Some true)). Qed.
