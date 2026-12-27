(* BSIM7_8812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66028014643947 ops=40656158 p=12 *)
Lemma bsim_8812_00 : halts (TM_from_str "1RB0RE_1LC0RG_0LF1LD_1RA0LC_0RD1LC_1LD0LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40656174). vm_cast_no_check (eq_refl (Some true)). Qed.
