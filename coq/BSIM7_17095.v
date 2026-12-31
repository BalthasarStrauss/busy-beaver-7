(* BSIM7_17095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45846247200545 ops=23627499 p=10 *)
Lemma bsim_17095_00 : halts (TM_from_str "1RB1LF_1RC0RE_1LD1RF_0RA0LE_1LD1RC_1RG0LD_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23627515). vm_cast_no_check (eq_refl (Some true)). Qed.
