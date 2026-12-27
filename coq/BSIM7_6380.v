(* BSIM7_6380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36949695489445 ops=20891050 p=12 *)
Lemma bsim_6380_00 : halts (TM_from_str "1RB0LA_0RC1RE_1RD1LA_1LE0RF_---1LF_1LF1RG_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20891066). vm_cast_no_check (eq_refl (Some true)). Qed.
