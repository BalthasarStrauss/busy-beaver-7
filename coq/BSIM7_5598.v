(* BSIM7_5598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82283517891060 ops=29471585 p=12 *)
Lemma bsim_5598_00 : halts (TM_from_str "1RB0LG_1LC0RE_0RD0LC_0LE1LF_1LC1RG_0RA0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.
