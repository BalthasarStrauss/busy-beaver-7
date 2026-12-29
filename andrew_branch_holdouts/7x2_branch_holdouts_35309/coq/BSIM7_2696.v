(* BSIM7_2696.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2696) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14771405676 ops=20280672 p=10 *)
Lemma bsim_2696_00 : halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0LF_0RA1LB_1RG1LF_1RF0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20280688). vm_cast_no_check (eq_refl (Some true)). Qed.
