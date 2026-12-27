(* BSIM7_7274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25947998520213 ops=27589552 p=12 *)
Lemma bsim_7274_00 : halts (TM_from_str "1RB0RG_1LC1LF_0RA1RD_1RC0RE_1LF1LC_0LB0LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27589568). vm_cast_no_check (eq_refl (Some true)). Qed.
