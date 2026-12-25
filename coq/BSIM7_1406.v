(* BSIM7_1406.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25841275073 ops=21070638 p=9 *)
Lemma bsim_1406_00 : halts (TM_from_str "1RB1LC_0RC0RF_1LD0LD_1LE1LA_1RC1LE_0RG---_1RE1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21070654). vm_cast_no_check (eq_refl (Some true)). Qed.
