(* BSIM7_17980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54210577524641 ops=21119256 p=12 *)
Lemma bsim_17980_00 : halts (TM_from_str "1RB0RC_0LA---_1LD0RE_1LE1RG_1RF1LF_1RD0LF_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21119272). vm_cast_no_check (eq_refl (Some true)). Qed.
