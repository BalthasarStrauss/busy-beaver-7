(* BSIM7_11666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109764914665 ops=47538512 p=6 *)
Lemma bsim_11666_00 : halts (TM_from_str "1RB1RE_1RC0RA_1LD0LF_0RE0LD_0LC1RF_0RB1RG_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47538528). vm_cast_no_check (eq_refl (Some true)). Qed.
