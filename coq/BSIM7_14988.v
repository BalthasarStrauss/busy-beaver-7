(* BSIM7_14988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240930495 ops=26164529 p=12 *)
Lemma bsim_14988_00 : halts (TM_from_str "1RB0RF_1LC1RA_1RD0LD_1LE0LA_0RB1LC_1RC0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164545). vm_cast_no_check (eq_refl (Some true)). Qed.
