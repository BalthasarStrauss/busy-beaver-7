(* BSIM7_4106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67540290791 ops=32191294 p=6 *)
Lemma bsim_4106_00 : halts (TM_from_str "1RB1LC_0LC0RD_1LA1LD_0LE1LG_0RA0LF_1LE1RD_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32191310). vm_cast_no_check (eq_refl (Some true)). Qed.
