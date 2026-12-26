(* BSIM7_1581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61027523169891 ops=24807284 p=10 *)
Lemma bsim_1581_00 : halts (TM_from_str "1RB0RF_0RC---_0LD1RF_1RC1LE_0LF1LC_1RG0LE_1RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24807300). vm_cast_no_check (eq_refl (Some true)). Qed.
