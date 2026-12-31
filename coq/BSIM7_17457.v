(* BSIM7_17457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22213041548206 ops=20589546 p=10 *)
Lemma bsim_17457_00 : halts (TM_from_str "1RB1LE_1RC0RG_0RD0LD_1LE1RF_0LA0LE_1RA---_0RA0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20589562). vm_cast_no_check (eq_refl (Some true)). Qed.
