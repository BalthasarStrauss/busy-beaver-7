(* BSIM7_5155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=340443679567 ops=29459031 p=7 *)
Lemma bsim_5155_00 : halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1RE1RA_1RF0LB_1LA1RE_0RC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 29459047). vm_cast_no_check (eq_refl (Some true)). Qed.
