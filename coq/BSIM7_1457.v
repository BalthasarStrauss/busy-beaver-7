(* BSIM7_1457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181323259579 ops=23624825 p=8 *)
Lemma bsim_1457_00 : halts (TM_from_str "1RB0RD_1RC0LE_1LD1LC_1RE1RA_1LF1RE_---1LG_1LB1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23624841). vm_cast_no_check (eq_refl (Some true)). Qed.
