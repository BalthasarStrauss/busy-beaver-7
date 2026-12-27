(* BSIM7_5616.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37765756190885 ops=31779653 p=12 *)
Lemma bsim_5616_00 : halts (TM_from_str "1RB1LC_1LC1LF_1RD0LB_1RG0RE_0RF---_0LC1RF_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31779669). vm_cast_no_check (eq_refl (Some true)). Qed.
