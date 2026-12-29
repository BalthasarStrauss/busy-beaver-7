(* BSIM7_12860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6303341416254 ops=31462678 p=12 *)
Lemma bsim_12860_00 : halts (TM_from_str "1RB1LC_1LA1LG_0LD0LA_1RE0LB_1RF0RE_1LC1RD_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31462694). vm_cast_no_check (eq_refl (Some true)). Qed.
