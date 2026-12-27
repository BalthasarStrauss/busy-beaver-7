(* BSIM7_5742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7879357484782 ops=22532790 p=4 *)
Lemma bsim_5742_00 : halts (TM_from_str "1RB---_1LC0RF_1RA1LD_1LE1RB_0LF0LD_1RG1RD_1RC0RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22532806). vm_cast_no_check (eq_refl (Some true)). Qed.
