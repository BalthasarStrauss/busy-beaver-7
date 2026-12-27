(* BSIM7_4096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71799063057 ops=31131065 p=10 *)
Lemma bsim_4096_00 : halts (TM_from_str "1RB1LD_1RC1RE_1LA0RG_0LA1LA_0RD0LF_0RB1LE_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31131081). vm_cast_no_check (eq_refl (Some true)). Qed.
