(* BSIM7_11805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102991659682 ops=25547591 p=12 *)
Lemma bsim_11805_00 : halts (TM_from_str "1RB1RF_1RC1LF_1LD0RB_0LE0LD_1RE1LC_0LB0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25547607). vm_cast_no_check (eq_refl (Some true)). Qed.
