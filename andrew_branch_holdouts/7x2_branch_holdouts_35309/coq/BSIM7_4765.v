(* BSIM7_4765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104519101298 ops=58399774 p=12 *)
Lemma bsim_4765_00 : halts (TM_from_str "1RB1RE_0LC0RF_0RD1LC_1RA1LE_1RA0LD_1RG---_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58399790). vm_cast_no_check (eq_refl (Some true)). Qed.
