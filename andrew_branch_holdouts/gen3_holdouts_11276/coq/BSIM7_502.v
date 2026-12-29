(* BSIM7_502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19205932726 ops=13953382 p=12 *)
Lemma bsim_502_00 : halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13953398). vm_cast_no_check (eq_refl (Some true)). Qed.
