(* BSIM7_12898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=289917171508 ops=37199152 p=8 *)
Lemma bsim_12898_00 : halts (TM_from_str "1RB1LG_1LC1RB_1LD1RD_0RB0RE_0RF0LC_1LF1LA_---0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37199168). vm_cast_no_check (eq_refl (Some true)). Qed.
