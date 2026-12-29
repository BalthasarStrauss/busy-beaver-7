(* BSIM7_12820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18473204693885 ops=25869401 p=8 *)
Lemma bsim_12820_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_0LE0LC_1LF1LC_1LA---_1LA1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25869417). vm_cast_no_check (eq_refl (Some true)). Qed.
