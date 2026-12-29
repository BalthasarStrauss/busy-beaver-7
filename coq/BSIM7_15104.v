(* BSIM7_15104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54201594588 ops=26169007 p=12 *)
Lemma bsim_15104_00 : halts (TM_from_str "1RB1LA_1LC1RF_0RG0LD_1RE---_1RA0RC_0RA0LG_0RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26169023). vm_cast_no_check (eq_refl (Some true)). Qed.
