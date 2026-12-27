(* BSIM7_4754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16028150832973 ops=20978855 p=7 *)
Lemma bsim_4754_00 : halts (TM_from_str "1RB0LA_0RC0RE_1LC1RD_0RF1LE_1RG0LA_1RA0RB_0RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20978871). vm_cast_no_check (eq_refl (Some true)). Qed.
