(* BSIM7_7990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63673094357 ops=21261182 p=8 *)
Lemma bsim_7990_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA1RB_0LG1LB_0RG0LF_---1LD_1RB0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21261198). vm_cast_no_check (eq_refl (Some true)). Qed.
