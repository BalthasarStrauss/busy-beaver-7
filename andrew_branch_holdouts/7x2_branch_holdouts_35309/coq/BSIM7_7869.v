(* BSIM7_7869.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7869) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=462090897786 ops=606131955 p=4 *)
Lemma bsim_7869_00 : halts (TM_from_str "1RB0RA_1LC0RE_1LA1LD_0LB1LG_1LD0RF_1LA1LG_1RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 606131971). vm_cast_no_check (eq_refl (Some true)). Qed.
