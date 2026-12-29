(* BSIM7_4139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8818143920286 ops=44771843 p=6 *)
Lemma bsim_4139_00 : halts (TM_from_str "1RB0RG_0RC0LB_1LD1RE_1LB---_1RD0RF_1RA0RB_0RA1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44771859). vm_cast_no_check (eq_refl (Some true)). Qed.
