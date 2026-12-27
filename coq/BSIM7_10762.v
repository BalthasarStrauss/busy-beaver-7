(* BSIM7_10762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131436512545 ops=45124093 p=12 *)
Lemma bsim_10762_00 : halts (TM_from_str "1RB1RA_1LC1RG_1LD1LB_0LE0LB_1RF---_1RF0RA_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45124109). vm_cast_no_check (eq_refl (Some true)). Qed.
