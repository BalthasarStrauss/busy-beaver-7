(* BSIM7_13527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73096266654161 ops=25328171 p=12 *)
Lemma bsim_13527_00 : halts (TM_from_str "1RB0LG_1LC0RB_0RC1LD_0LE0LA_1RA1LF_---0LC_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25328187). vm_cast_no_check (eq_refl (Some true)). Qed.
