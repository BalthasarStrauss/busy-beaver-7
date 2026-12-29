(* BSIM7_14043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37987003871720 ops=21017930 p=10 *)
Lemma bsim_14043_00 : halts (TM_from_str "1RB1LF_1LC0RG_1LD0LB_1RE0LC_0LA0RD_0RB0LA_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21017946). vm_cast_no_check (eq_refl (Some true)). Qed.
