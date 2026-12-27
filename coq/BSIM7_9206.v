(* BSIM7_9206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87624763752727 ops=39423764 p=7 *)
Lemma bsim_9206_00 : halts (TM_from_str "1RB0RD_1RC0RB_0LA1RB_1LE1LG_1LF---_1RF0LD_0LA1LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 39423780). vm_cast_no_check (eq_refl (Some true)). Qed.
