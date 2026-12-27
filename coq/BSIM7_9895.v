(* BSIM7_9895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214628493917520 ops=43266879 p=12 *)
Lemma bsim_9895_00 : halts (TM_from_str "1RB0RF_1RC0RG_1RD0LC_1LE0RE_1RA1LC_0LC1RA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43266895). vm_cast_no_check (eq_refl (Some true)). Qed.
