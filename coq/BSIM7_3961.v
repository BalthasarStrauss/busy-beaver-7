(* BSIM7_3961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40124082271180 ops=27729045 p=12 *)
Lemma bsim_3961_00 : halts (TM_from_str "1RB0RD_0RC0LA_1LD1LG_1LE1RB_0LA1LF_0LC---_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27729061). vm_cast_no_check (eq_refl (Some true)). Qed.
