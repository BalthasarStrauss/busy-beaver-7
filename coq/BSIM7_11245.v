(* BSIM7_11245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=591445933055860 ops=46689331 p=12 *)
Lemma bsim_11245_00 : halts (TM_from_str "1RB---_0RC0LF_1LD0RF_1LE0LD_1RC1RE_1RG0LC_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46689347). vm_cast_no_check (eq_refl (Some true)). Qed.
