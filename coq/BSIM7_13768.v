(* BSIM7_13768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30920971060 ops=21627218 p=12 *)
Lemma bsim_13768_00 : halts (TM_from_str "1RB1LF_1LC1RA_1RD1LC_1RD1RE_0RG1RB_0LD0LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21627234). vm_cast_no_check (eq_refl (Some true)). Qed.
