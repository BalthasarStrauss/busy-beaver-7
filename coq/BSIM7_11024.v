(* BSIM7_11024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61629658805608 ops=21998050 p=7 *)
Lemma bsim_11024_00 : halts (TM_from_str "1RB1LC_0RC0RB_1LD1LA_1LE1LF_1RF1RC_---0LG_1RE1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21998066). vm_cast_no_check (eq_refl (Some true)). Qed.
