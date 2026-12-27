(* BSIM7_8048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8048) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52157509533967 ops=29006112 p=12 *)
Lemma bsim_8048_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LD1RB_1LE1LF_0RD1LC_0LA---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29006128). vm_cast_no_check (eq_refl (Some true)). Qed.
