(* BSIM7_5653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9002937596953 ops=35681587 p=12 *)
Lemma bsim_5653_00 : halts (TM_from_str "1RB0LF_0RC0RA_1LD0RA_1LE0LB_1RD0LC_1LA1LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35681603). vm_cast_no_check (eq_refl (Some true)). Qed.
