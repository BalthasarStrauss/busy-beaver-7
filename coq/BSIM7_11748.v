(* BSIM7_11748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48080976968047 ops=26804416 p=12 *)
Lemma bsim_11748_00 : halts (TM_from_str "1RB0RB_1LC1RA_1RB1LD_0LE1LF_1RF---_1LA0LG_1LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26804432). vm_cast_no_check (eq_refl (Some true)). Qed.
