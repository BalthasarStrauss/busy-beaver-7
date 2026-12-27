(* BSIM7_4866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63422585713 ops=20617593 p=12 *)
Lemma bsim_4866_00 : halts (TM_from_str "1RB1LA_1LC0RF_1RD1LD_1RE1LG_0LE1RF_1RB0RC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20617609). vm_cast_no_check (eq_refl (Some true)). Qed.
