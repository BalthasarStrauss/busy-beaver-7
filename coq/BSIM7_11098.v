(* BSIM7_11098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89482865155716 ops=31596116 p=12 *)
Lemma bsim_11098_00 : halts (TM_from_str "1RB0LF_1LC0RB_0LE1LD_1LC---_1RF1LG_0LG1LG_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31596132). vm_cast_no_check (eq_refl (Some true)). Qed.
