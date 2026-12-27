(* BSIM7_11415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191787901558387 ops=47302263 p=9 *)
Lemma bsim_11415_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LB1LF_0RG0LE_0RF1RA_1RC0LA_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47302279). vm_cast_no_check (eq_refl (Some true)). Qed.
