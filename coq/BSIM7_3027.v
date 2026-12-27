(* BSIM7_3027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41707793159478 ops=33425572 p=12 *)
Lemma bsim_3027_00 : halts (TM_from_str "1RB1LA_0RC0LF_1RD1RB_1RE0RG_1LB---_0LA1LF_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33425588). vm_cast_no_check (eq_refl (Some true)). Qed.
