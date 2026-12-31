(* BSIM7_18103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30790317697059 ops=20128581 p=12 *)
Lemma bsim_18103_00 : halts (TM_from_str "1RB0RB_1RC1RB_1LD0RA_0RA0LE_---1LF_1LG0RE_0LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20128597). vm_cast_no_check (eq_refl (Some true)). Qed.
