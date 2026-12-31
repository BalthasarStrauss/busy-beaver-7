(* BSIM7_18200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34910148037687 ops=21934248 p=8 *)
Lemma bsim_18200_00 : halts (TM_from_str "1RB0RF_0LC0RA_---1LD_1LE0LE_1RB0LD_1RG1LB_1RA0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21934264). vm_cast_no_check (eq_refl (Some true)). Qed.
