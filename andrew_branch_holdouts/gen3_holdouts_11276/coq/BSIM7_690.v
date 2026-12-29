(* BSIM7_690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136562990 ops=26166418 p=12 *)
Lemma bsim_690_00 : halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166434). vm_cast_no_check (eq_refl (Some true)). Qed.
