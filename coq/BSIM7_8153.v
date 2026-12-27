(* BSIM7_8153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102485835275583 ops=37079339 p=12 *)
Lemma bsim_8153_00 : halts (TM_from_str "1RB1RA_0LC0RF_0RD1LD_1LE1LG_0LF---_1RA0RB_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37079355). vm_cast_no_check (eq_refl (Some true)). Qed.
