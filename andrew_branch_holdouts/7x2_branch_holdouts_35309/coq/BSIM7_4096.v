(* BSIM7_4096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302690001682 ops=43472288 p=12 *)
Lemma bsim_4096_00 : halts (TM_from_str "1RB0LD_1LC1RE_0LD0LC_1RE1RB_0RA0RF_0RG---_1LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43472304). vm_cast_no_check (eq_refl (Some true)). Qed.
