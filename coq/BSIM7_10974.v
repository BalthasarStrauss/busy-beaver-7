(* BSIM7_10974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168444418957421 ops=46405608 p=12 *)
Lemma bsim_10974_00 : halts (TM_from_str "1RB1RF_0LC1RE_1RD1LC_1RA1LB_1RG0LD_1RA0RF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46405624). vm_cast_no_check (eq_refl (Some true)). Qed.
