(* BSIM7_4234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143343815813868 ops=30291893 p=12 *)
Lemma bsim_4234_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_---1LC_1LA0LA_1RG0RG_0RB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30291909). vm_cast_no_check (eq_refl (Some true)). Qed.
