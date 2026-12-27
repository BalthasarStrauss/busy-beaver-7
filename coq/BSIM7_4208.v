(* BSIM7_4208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23672631587 ops=27024161 p=10 *)
Lemma bsim_4208_00 : halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_0LE1LF_0LB0RG_1RG0LA_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27024177). vm_cast_no_check (eq_refl (Some true)). Qed.
