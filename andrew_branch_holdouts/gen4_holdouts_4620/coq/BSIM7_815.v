(* BSIM7_815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140840474334 ops=2143501101 p=12 *)
Lemma bsim_815_00 : halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF1RA_1RA0LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2143501117). vm_cast_no_check (eq_refl (Some true)). Qed.
