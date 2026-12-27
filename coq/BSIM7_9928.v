(* BSIM7_9928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=397198744880162 ops=43374959 p=12 *)
Lemma bsim_9928_00 : halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_0LE1LD_1RA1LC_---0RA_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43374975). vm_cast_no_check (eq_refl (Some true)). Qed.
