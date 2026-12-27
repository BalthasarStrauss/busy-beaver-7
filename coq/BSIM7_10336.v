(* BSIM7_10336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=357418516115961 ops=44049801 p=12 *)
Lemma bsim_10336_00 : halts (TM_from_str "1RB1RC_1LC0RG_1RD0LB_1LF1RE_0LA1RB_0RA0LC_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44049817). vm_cast_no_check (eq_refl (Some true)). Qed.
