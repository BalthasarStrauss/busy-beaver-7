(* BSIM7_5435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84061458690 ops=31033379 p=12 *)
Lemma bsim_5435_00 : halts (TM_from_str "1RB0RB_1LC1RF_0RG1LD_0LE1RA_1LF1LD_0RD1LE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033395). vm_cast_no_check (eq_refl (Some true)). Qed.
