(* BSIM7_17330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131164337312140 ops=21440247 p=12 *)
Lemma bsim_17330_00 : halts (TM_from_str "1RB0RE_1LC---_1LD0LC_1RA0LG_0RF0RE_1LB1RD_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21440263). vm_cast_no_check (eq_refl (Some true)). Qed.
