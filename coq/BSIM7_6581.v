(* BSIM7_6581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28608171840 ops=33058775 p=3 *)
Lemma bsim_6581_00 : halts (TM_from_str "1RB0LG_0RC1RA_1LD1LA_0LE1LB_0LF0LD_1RA0LC_---0RA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 33058791). vm_cast_no_check (eq_refl (Some true)). Qed.
