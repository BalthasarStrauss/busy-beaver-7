(* BSIM7_11886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44469074983327 ops=32465850 p=12 *)
Lemma bsim_11886_00 : halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_0RE1RB_1RF---_0RA1LF_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32465866). vm_cast_no_check (eq_refl (Some true)). Qed.
