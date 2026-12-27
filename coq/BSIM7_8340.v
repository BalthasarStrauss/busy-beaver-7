(* BSIM7_8340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113495789207 ops=39133901 p=12 *)
Lemma bsim_8340_00 : halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1LE1LF_1RA1LG_1LD1LD_0RG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39133917). vm_cast_no_check (eq_refl (Some true)). Qed.
