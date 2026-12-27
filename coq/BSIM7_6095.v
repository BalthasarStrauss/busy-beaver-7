(* BSIM7_6095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65225479558 ops=21952231 p=12 *)
Lemma bsim_6095_00 : halts (TM_from_str "1RB1LF_0LC0RD_1LA0LB_1RE1LG_1RC0RE_0LC0LD_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21952247). vm_cast_no_check (eq_refl (Some true)). Qed.
