(* BSIM7_9248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29189693738833 ops=41514169 p=8 *)
Lemma bsim_9248_00 : halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LC1LD_0RA0RA_1RG0RB_---1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514185). vm_cast_no_check (eq_refl (Some true)). Qed.
