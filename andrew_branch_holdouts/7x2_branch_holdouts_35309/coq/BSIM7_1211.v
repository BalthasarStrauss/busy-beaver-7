(* BSIM7_1211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294122927349 ops=2330380 p=12 *)
Lemma bsim_1211_00 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330396). vm_cast_no_check (eq_refl (Some true)). Qed.
