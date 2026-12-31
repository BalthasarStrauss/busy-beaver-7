(* BSIM7_15563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36561440556 ops=23201917 p=12 *)
Lemma bsim_15563_00 : halts (TM_from_str "1RB1LF_0RC1LG_1LD0RA_1LE1LG_1LF1LD_0LA1RB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23201933). vm_cast_no_check (eq_refl (Some true)). Qed.
