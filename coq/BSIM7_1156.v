(* BSIM7_1156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52257428322544 ops=22531384 p=9 *)
Lemma bsim_1156_00 : halts (TM_from_str "1RB0LA_0RC0RD_1LD1RD_1LE0RA_---0LF_1LG0LA_1LB1RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22531400). vm_cast_no_check (eq_refl (Some true)). Qed.
