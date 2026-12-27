(* BSIM7_6116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25215467580254 ops=24128780 p=10 *)
Lemma bsim_6116_00 : halts (TM_from_str "1RB0LF_1RC0RB_1LD1RG_0RA0LE_1LD0LE_1RG---_0RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24128796). vm_cast_no_check (eq_refl (Some true)). Qed.
