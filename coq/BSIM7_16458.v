(* BSIM7_16458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49727836011272 ops=20769877 p=10 *)
Lemma bsim_16458_00 : halts (TM_from_str "1RB0LE_1RC0RE_1LD1RF_1LE0LD_1RC0RA_1RG---_1LG1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20769893). vm_cast_no_check (eq_refl (Some true)). Qed.
