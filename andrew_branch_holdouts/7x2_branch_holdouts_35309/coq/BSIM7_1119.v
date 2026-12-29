(* BSIM7_1119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367653535431 ops=2330380 p=12 *)
Lemma bsim_1119_00 : halts (TM_from_str "1RB0LC_0RC0RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330396). vm_cast_no_check (eq_refl (Some true)). Qed.
