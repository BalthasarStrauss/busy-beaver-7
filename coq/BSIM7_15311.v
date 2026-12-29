(* BSIM7_15311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78517282515 ops=22677011 p=12 *)
Lemma bsim_15311_00 : halts (TM_from_str "1RB0RG_0RC---_0RD1LC_1LE1RD_1LF0LF_0LA1LG_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22677027). vm_cast_no_check (eq_refl (Some true)). Qed.
