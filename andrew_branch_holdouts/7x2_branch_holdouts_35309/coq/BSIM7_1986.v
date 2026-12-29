(* BSIM7_1986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3269524037230 ops=8049046 p=6 *)
Lemma bsim_1986_00 : halts (TM_from_str "1RB---_1LC1LG_0LD1LB_1LE0LD_1LF0LB_0RB0RF_1RF0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 8049062). vm_cast_no_check (eq_refl (Some true)). Qed.
