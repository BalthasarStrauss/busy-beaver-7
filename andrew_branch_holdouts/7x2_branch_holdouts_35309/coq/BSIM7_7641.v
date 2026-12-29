(* BSIM7_7641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18022388318 ops=445747986 p=6 *)
Lemma bsim_7641_00 : halts (TM_from_str "1RB0RB_1LC---_0LD1LC_1RE1RF_1RF1RE_1RG0RD_0RA0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 445748002). vm_cast_no_check (eq_refl (Some true)). Qed.
