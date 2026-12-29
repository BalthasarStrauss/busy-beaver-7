(* BSIM7_11718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38903531971257 ops=23230062 p=12 *)
Lemma bsim_11718_00 : halts (TM_from_str "1RB0LB_1LC0RC_1RE1LD_0LB1LG_1RA0RF_0RE0LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23230078). vm_cast_no_check (eq_refl (Some true)). Qed.
