(* BSIM7_13111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63811729506 ops=20070918 p=12 *)
Lemma bsim_13111_00 : halts (TM_from_str "1RB1LB_1LC0LG_0LA0LD_1RD1RE_0LE0RF_1LB1RF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20070934). vm_cast_no_check (eq_refl (Some true)). Qed.
