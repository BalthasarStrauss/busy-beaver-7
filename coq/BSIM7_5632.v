(* BSIM7_5632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87639835495058 ops=34342108 p=7 *)
Lemma bsim_5632_00 : halts (TM_from_str "1RB0LA_1LC0RG_0RE1LD_0LE1RA_0RF0RD_1RB---_1LC1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
