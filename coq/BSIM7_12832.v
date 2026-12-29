(* BSIM7_12832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33213871281945 ops=27690670 p=12 *)
Lemma bsim_12832_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA0RE_0LA1LD_1RE0RA_0RG---_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27690686). vm_cast_no_check (eq_refl (Some true)). Qed.
