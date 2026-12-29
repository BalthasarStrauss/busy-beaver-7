(* BSIM7_1210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294122927351 ops=2330380 p=12 *)
Lemma bsim_1210_00 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330396). vm_cast_no_check (eq_refl (Some true)). Qed.
