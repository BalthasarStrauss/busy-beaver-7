(* BSIM7_11332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35086758825 ops=46879743 p=12 *)
Lemma bsim_11332_00 : halts (TM_from_str "1RB0RG_1LC0RC_1RE1LD_0LE0LF_1RF0LE_0RA0LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46879759). vm_cast_no_check (eq_refl (Some true)). Qed.
