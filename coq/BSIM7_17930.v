(* BSIM7_17930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14238408298272 ops=23747928 p=12 *)
Lemma bsim_17930_00 : halts (TM_from_str "1RB1RE_0RC---_1LD1RD_0RA1LG_0RF0RE_1LF0LA_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23747944). vm_cast_no_check (eq_refl (Some true)). Qed.
