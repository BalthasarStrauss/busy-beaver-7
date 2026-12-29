(* BSIM7_2385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8989652338425 ops=15143178 p=12 *)
Lemma bsim_2385_00 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0RB_1LE1LD_1RA0LD_0LG0RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 15143194). vm_cast_no_check (eq_refl (Some true)). Qed.
