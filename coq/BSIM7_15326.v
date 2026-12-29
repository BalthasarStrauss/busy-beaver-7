(* BSIM7_15326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25371221646579 ops=24166938 p=12 *)
Lemma bsim_15326_00 : halts (TM_from_str "1RB1RG_0RC---_1RD0RA_0LE1RF_0LF1LE_1LG0LA_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24166954). vm_cast_no_check (eq_refl (Some true)). Qed.
