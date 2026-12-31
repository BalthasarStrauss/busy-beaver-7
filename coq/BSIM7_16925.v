(* BSIM7_16925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9671762982313 ops=22826892 p=12 *)
Lemma bsim_16925_00 : halts (TM_from_str "1RB0RG_1LC0LC_0LD1LB_1RE1RA_1RF---_1RA0RF_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22826908). vm_cast_no_check (eq_refl (Some true)). Qed.
