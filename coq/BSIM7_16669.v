(* BSIM7_16669.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27318399342006 ops=22782212 p=12 *)
Lemma bsim_16669_00 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_0RE0RD_0RF1RD_0LA1RE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22782228). vm_cast_no_check (eq_refl (Some true)). Qed.
