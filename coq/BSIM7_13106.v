(* BSIM7_13106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105153485482206 ops=39450473 p=10 *)
Lemma bsim_13106_00 : halts (TM_from_str "1RB0LF_1LC1RG_1LD0LC_1RE0LC_0RA1RE_1LF1RE_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39450489). vm_cast_no_check (eq_refl (Some true)). Qed.
