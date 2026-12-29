(* BSIM7_13066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171819708298 ops=34087152 p=12 *)
Lemma bsim_13066_00 : halts (TM_from_str "1RB1RG_1RC1RA_1LD0RE_1RE1LC_1LC0LF_0RB1LF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34087168). vm_cast_no_check (eq_refl (Some true)). Qed.
