(* BSIM7_9421.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24616958824274 ops=42326865 p=12 *)
Lemma bsim_9421_00 : halts (TM_from_str "1RB1RE_1RC0RG_0LD1RB_1RG1LE_1LD0RF_---1LC_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42326881). vm_cast_no_check (eq_refl (Some true)). Qed.
