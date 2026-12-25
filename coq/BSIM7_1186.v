(* BSIM7_1186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16645812536976 ops=22361527 p=12 *)
Lemma bsim_1186_00 : halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0RB0LC_1RF1RG_0LF0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22361543). vm_cast_no_check (eq_refl (Some true)). Qed.
