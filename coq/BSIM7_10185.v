(* BSIM7_10185.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135197359660320 ops=39450473 p=10 *)
Lemma bsim_10185_00 : halts (TM_from_str "1RB1LD_1LC1RG_0LD0LC_1RE1RB_1RF0RA_1LE1RF_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39450489). vm_cast_no_check (eq_refl (Some true)). Qed.
