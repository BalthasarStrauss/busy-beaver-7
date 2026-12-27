(* BSIM7_10980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299616766566120 ops=46426095 p=12 *)
Lemma bsim_10980_00 : halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1RE0RG_1LF0RD_1LD0LF_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46426111). vm_cast_no_check (eq_refl (Some true)). Qed.
