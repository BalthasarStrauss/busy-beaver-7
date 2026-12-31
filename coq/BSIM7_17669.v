(* BSIM7_17669.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32104983852904 ops=24860442 p=9 *)
Lemma bsim_17669_00 : halts (TM_from_str "1RB0LE_1RC0RF_1LD1LC_1RA0LC_---1RF_1RA1RG_0RE0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24860458). vm_cast_no_check (eq_refl (Some true)). Qed.
