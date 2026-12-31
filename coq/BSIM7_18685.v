(* BSIM7_18685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39000728710081 ops=23926433 p=12 *)
Lemma bsim_18685_00 : halts (TM_from_str "1RB0RG_0RC0LC_1LD1LE_0LE0RB_1RF1LD_0RC0RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926449). vm_cast_no_check (eq_refl (Some true)). Qed.
