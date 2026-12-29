(* BSIM7_12452.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40602083846 ops=22944406 p=12 *)
Lemma bsim_12452_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_0LA1LE_0LD1LD_0RG0RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22944422). vm_cast_no_check (eq_refl (Some true)). Qed.
