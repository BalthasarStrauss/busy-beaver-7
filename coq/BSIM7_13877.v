(* BSIM7_13877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=349969262702516 ops=20869423 p=10 *)
Lemma bsim_13877_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LA0RB_0LF0RE_0LD1LG_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20869439). vm_cast_no_check (eq_refl (Some true)). Qed.
