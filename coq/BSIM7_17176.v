(* BSIM7_17176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54601022743674 ops=23926436 p=12 *)
Lemma bsim_17176_00 : halts (TM_from_str "1RB0RD_1LC0LA_0LD1LD_1RE0LF_0RB0RE_0LA0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926452). vm_cast_no_check (eq_refl (Some true)). Qed.
