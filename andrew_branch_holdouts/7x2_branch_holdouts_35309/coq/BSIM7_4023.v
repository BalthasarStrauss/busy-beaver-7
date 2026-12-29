(* BSIM7_4023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43796416635 ops=39953078 p=12 *)
Lemma bsim_4023_00 : halts (TM_from_str "1RB1RF_1LC1RD_0LD1LC_1RA0RE_1LA1RE_1RG1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39953094). vm_cast_no_check (eq_refl (Some true)). Qed.
