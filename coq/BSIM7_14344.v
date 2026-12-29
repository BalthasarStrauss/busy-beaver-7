(* BSIM7_14344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68707510490652 ops=22924685 p=7 *)
Lemma bsim_14344_00 : halts (TM_from_str "1RB1RD_1RC0LG_1LD0RB_0RA0RE_---1RF_1LB1RA_0LF0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22924701). vm_cast_no_check (eq_refl (Some true)). Qed.
