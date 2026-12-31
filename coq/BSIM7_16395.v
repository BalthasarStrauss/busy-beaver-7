(* BSIM7_16395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42263179622473 ops=21627027 p=10 *)
Lemma bsim_16395_00 : halts (TM_from_str "1RB0LD_1LC0RE_0RA0LB_1LA1LF_1RC1RG_0LA0LE_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21627043). vm_cast_no_check (eq_refl (Some true)). Qed.
