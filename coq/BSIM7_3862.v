(* BSIM7_3862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66459381072178 ops=31678289 p=12 *)
Lemma bsim_3862_00 : halts (TM_from_str "1RB0LD_1LC1LD_1LE0RA_1LB1RF_1LA---_1RB0RG_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31678305). vm_cast_no_check (eq_refl (Some true)). Qed.
