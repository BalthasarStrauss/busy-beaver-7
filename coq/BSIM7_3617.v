(* BSIM7_3617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284164754719905 ops=39671956 p=11 *)
Lemma bsim_3617_00 : halts (TM_from_str "1RB0RD_1RC1LC_1RD0LC_0RE0RG_1LF1LC_1LE---_0RA0LG") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 39671972). vm_cast_no_check (eq_refl (Some true)). Qed.
