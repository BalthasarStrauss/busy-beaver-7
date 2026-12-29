(* BSIM7_1254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294125897798 ops=2330394 p=12 *)
Lemma bsim_1254_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA0RG_0RA0RD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330410). vm_cast_no_check (eq_refl (Some true)). Qed.
