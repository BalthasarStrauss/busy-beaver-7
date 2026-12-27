(* BSIM7_4875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43496543481237 ops=21409881 p=7 *)
Lemma bsim_4875_00 : halts (TM_from_str "1RB0RA_1LC0LD_---1LD_0LE1RG_1LF0LA_0LG0RA_1RA1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21409897). vm_cast_no_check (eq_refl (Some true)). Qed.
