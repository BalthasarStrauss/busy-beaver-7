(* BSIM7_14396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48909360624 ops=25112513 p=12 *)
Lemma bsim_14396_00 : halts (TM_from_str "1RB0RD_0RC0LE_1LC0LD_1RA1RF_1RD1LB_1LF1RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112529). vm_cast_no_check (eq_refl (Some true)). Qed.
