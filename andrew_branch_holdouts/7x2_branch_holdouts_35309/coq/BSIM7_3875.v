(* BSIM7_3875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67240837115171 ops=35243887 p=12 *)
Lemma bsim_3875_00 : halts (TM_from_str "1RB1RG_0LC1LD_1LF1RD_0RE0RA_1RC0LA_0RB0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243903). vm_cast_no_check (eq_refl (Some true)). Qed.
