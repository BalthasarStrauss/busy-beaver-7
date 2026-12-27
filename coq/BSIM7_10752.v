(* BSIM7_10752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46912470953030 ops=45087115 p=12 *)
Lemma bsim_10752_00 : halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1RE1RF_0LF0RB_1LD1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45087131). vm_cast_no_check (eq_refl (Some true)). Qed.
