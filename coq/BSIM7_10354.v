(* BSIM7_10354.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56954056367900 ops=44112469 p=12 *)
Lemma bsim_10354_00 : halts (TM_from_str "1RB0RE_0RC1LF_1RD0RG_1LE0LD_1RA0LD_0LC1RF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44112485). vm_cast_no_check (eq_refl (Some true)). Qed.
