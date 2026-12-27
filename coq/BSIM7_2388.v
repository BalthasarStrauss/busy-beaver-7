(* BSIM7_2388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28730975350588 ops=33065193 p=12 *)
Lemma bsim_2388_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD1RB_---1RE_1LF1LE_0LA0LG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
