(* BSIM7_11375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55298486439245 ops=47110187 p=10 *)
Lemma bsim_11375_00 : halts (TM_from_str "1RB0LA_1LC1RG_1LA1RD_1RF0RE_0LC1RD_1RA1LD_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 47110203). vm_cast_no_check (eq_refl (Some true)). Qed.
