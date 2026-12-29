(* BSIM7_14431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5439134109049 ops=21927642 p=8 *)
Lemma bsim_14431_00 : halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_0LC1LD_0LA1RE_1RG0RB_---1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21927658). vm_cast_no_check (eq_refl (Some true)). Qed.
