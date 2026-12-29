(* BSIM7_12080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89705212819904 ops=20461079 p=12 *)
Lemma bsim_12080_00 : halts (TM_from_str "1RB---_0LC1RE_1RA0LD_1LB0RF_1RD0RD_0LE0RG_1LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20461095). vm_cast_no_check (eq_refl (Some true)). Qed.
