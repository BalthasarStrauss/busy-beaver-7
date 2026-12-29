(* BSIM7_13809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13151132005270 ops=22135641 p=9 *)
Lemma bsim_13809_00 : halts (TM_from_str "1RB0LD_1RC0LC_1LA1RE_1LB0LD_0RF0RD_1RB0RG_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.
