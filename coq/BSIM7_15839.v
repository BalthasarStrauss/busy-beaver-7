(* BSIM7_15839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169296218452443 ops=27603086 p=12 *)
Lemma bsim_15839_00 : halts (TM_from_str "1RB0RF_0RC0RG_1RD1RG_1RE0LD_1LF1RA_1RC1LD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27603102). vm_cast_no_check (eq_refl (Some true)). Qed.
