(* BSIM7_6414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35191317627462 ops=24602450 p=12 *)
Lemma bsim_6414_00 : halts (TM_from_str "1RB1LD_1LC0RB_0RC0RA_1LE1LC_0LF0LG_1LA0LF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24602466). vm_cast_no_check (eq_refl (Some true)). Qed.
