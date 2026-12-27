(* BSIM7_7927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=290754109812899 ops=34135390 p=8 *)
Lemma bsim_7927_00 : halts (TM_from_str "1RB1LD_1RC0LA_1LA0RG_0LE1LC_1RF0LD_0RA---_1RE1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34135406). vm_cast_no_check (eq_refl (Some true)). Qed.
