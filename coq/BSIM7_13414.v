(* BSIM7_13414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91623452604809 ops=34103007 p=7 *)
Lemma bsim_13414_00 : halts (TM_from_str "1RB0LC_1LA1RD_0LD1LG_0RE1LF_0LF0LD_1LA0RF_0RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
