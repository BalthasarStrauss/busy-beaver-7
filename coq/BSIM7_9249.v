(* BSIM7_9249.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29733599826111 ops=41514169 p=8 *)
Lemma bsim_9249_00 : halts (TM_from_str "1RB0LD_1LC1RF_0RA1RD_1RC1LE_0LD1LE_1RG0RB_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514185). vm_cast_no_check (eq_refl (Some true)). Qed.
