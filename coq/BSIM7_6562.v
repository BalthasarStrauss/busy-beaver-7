(* BSIM7_6562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3603389989584 ops=30660966 p=12 *)
Lemma bsim_6562_00 : halts (TM_from_str "1RB0RA_0LC1RA_0LD1LC_1LA0LE_0LF1LE_1LD0LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30660982). vm_cast_no_check (eq_refl (Some true)). Qed.
