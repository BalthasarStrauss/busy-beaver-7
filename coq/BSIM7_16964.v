(* BSIM7_16964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144246989799565 ops=23453830 p=8 *)
Lemma bsim_16964_00 : halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE1RF_1LA0LD_1LD1LG_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23453846). vm_cast_no_check (eq_refl (Some true)). Qed.
