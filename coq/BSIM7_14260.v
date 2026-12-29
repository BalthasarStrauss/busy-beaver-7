(* BSIM7_14260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31534635999359 ops=24135552 p=12 *)
Lemma bsim_14260_00 : halts (TM_from_str "1RB0LD_1LC1RE_0LD0LC_1RE1RB_0RA0RF_1RG---_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24135568). vm_cast_no_check (eq_refl (Some true)). Qed.
