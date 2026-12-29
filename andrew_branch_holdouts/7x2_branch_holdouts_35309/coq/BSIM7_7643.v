(* BSIM7_7643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24182949117 ops=445984827 p=12 *)
Lemma bsim_7643_00 : halts (TM_from_str "1RB0LA_1RC1RG_0RD1RF_1LE0RF_1LA0LG_1LE1RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 445984843). vm_cast_no_check (eq_refl (Some true)). Qed.
