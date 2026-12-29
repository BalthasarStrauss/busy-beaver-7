(* BSIM7_14222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35586254457928 ops=20340501 p=8 *)
Lemma bsim_14222_00 : halts (TM_from_str "1RB0LA_1RC0RE_1LD0LE_---1LA_1RA0RF_1RG0LC_1RC1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20340517). vm_cast_no_check (eq_refl (Some true)). Qed.
