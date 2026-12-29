(* BSIM7_11643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47626294042263 ops=45008876 p=6 *)
Lemma bsim_11643_00 : halts (TM_from_str "1RB0RG_1RC1RE_0LD0LB_1RA1LC_1LD0RF_---0RE_1RB0RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45008892). vm_cast_no_check (eq_refl (Some true)). Qed.
