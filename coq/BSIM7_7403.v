(* BSIM7_7403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82585406756520 ops=21300622 p=12 *)
Lemma bsim_7403_00 : halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_1LB0LD_1RA---_1RG0RF_1RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21300638). vm_cast_no_check (eq_refl (Some true)). Qed.
