(* BSIM7_6335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160595642165887 ops=32361510 p=9 *)
Lemma bsim_6335_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1LC1LE_0LD1RF_0RG---_0RA0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 32361526). vm_cast_no_check (eq_refl (Some true)). Qed.
