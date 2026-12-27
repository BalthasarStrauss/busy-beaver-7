(* BSIM7_3194.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3194) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20076655324968 ops=23417759 p=12 *)
Lemma bsim_3194_00 : halts (TM_from_str "1RB0RB_1LC1RF_0LE1LD_1LE0LD_1RF0LG_0RA1RF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23417775). vm_cast_no_check (eq_refl (Some true)). Qed.
