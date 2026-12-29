(* BSIM7_021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 21) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11855862547 ops=8139964 p=12 *)
Lemma bsim_021_00 : halts (TM_from_str "1RB0LG_1LB0LC_1RA0RD_0LE---_1LF0RD_0LA1RG_1LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8139980). vm_cast_no_check (eq_refl (Some true)). Qed.
