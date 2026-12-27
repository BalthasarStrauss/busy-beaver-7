(* BSIM7_2929.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2929) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49255284963 ops=21747228 p=12 *)
Lemma bsim_2929_00 : halts (TM_from_str "1RB1RF_1LC---_0RE0LD_1LE0LG_1RA1LF_1RA0RC_1RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21747244). vm_cast_no_check (eq_refl (Some true)). Qed.
