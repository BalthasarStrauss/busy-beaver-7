(* BSIM7_7460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17704884940 ops=342616219 p=12 *)
Lemma bsim_7460_00 : halts (TM_from_str "1RB1RE_1RC0LB_1RD1LC_1RE1LB_1RF1RA_0LD0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 342616235). vm_cast_no_check (eq_refl (Some true)). Qed.
