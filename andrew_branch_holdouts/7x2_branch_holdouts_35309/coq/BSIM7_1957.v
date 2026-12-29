(* BSIM7_1957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1425606642072 ops=7910210 p=9 *)
Lemma bsim_1957_00 : halts (TM_from_str "1RB0LC_1RC1RD_0LA1LA_1RE0LD_0RF1RG_1LB0RA_0RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 7910226). vm_cast_no_check (eq_refl (Some true)). Qed.
