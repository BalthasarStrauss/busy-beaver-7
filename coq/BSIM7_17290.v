(* BSIM7_17290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89745883734094 ops=24251927 p=12 *)
Lemma bsim_17290_00 : halts (TM_from_str "1RB0RF_1LC1LB_0LF1LD_0LE---_1RA1LE_1RG0LB_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24251943). vm_cast_no_check (eq_refl (Some true)). Qed.
