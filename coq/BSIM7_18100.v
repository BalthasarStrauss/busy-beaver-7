(* BSIM7_18100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55956072463 ops=20015894 p=12 *)
Lemma bsim_18100_00 : halts (TM_from_str "1RB1RA_0RC1RB_1LD1RF_1LE0LC_0LF1LD_0RG---_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20015910). vm_cast_no_check (eq_refl (Some true)). Qed.
