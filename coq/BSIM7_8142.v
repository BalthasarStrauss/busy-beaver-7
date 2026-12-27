(* BSIM7_8142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=202170818610254 ops=36496700 p=8 *)
Lemma bsim_8142_00 : halts (TM_from_str "1RB0RE_1RC0LB_1LD0RD_1RG0LA_1LF---_1RB0RA_0LF1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36496716). vm_cast_no_check (eq_refl (Some true)). Qed.
