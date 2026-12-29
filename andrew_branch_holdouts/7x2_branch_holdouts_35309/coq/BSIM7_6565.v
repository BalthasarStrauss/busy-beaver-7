(* BSIM7_6565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1623701228874604 ops=120730965 p=12 *)
Lemma bsim_6565_00 : halts (TM_from_str "1RB1LG_1LC0RG_0LD0LC_1RE1RA_0RF---_1RA1RD_0LG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 120730981). vm_cast_no_check (eq_refl (Some true)). Qed.
