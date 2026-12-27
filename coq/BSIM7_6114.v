(* BSIM7_6114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47495590043703 ops=23748259 p=12 *)
Lemma bsim_6114_00 : halts (TM_from_str "1RB0RD_0LC---_1LD1LC_1RE0LA_0RF1RD_1LC1RG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23748275). vm_cast_no_check (eq_refl (Some true)). Qed.
