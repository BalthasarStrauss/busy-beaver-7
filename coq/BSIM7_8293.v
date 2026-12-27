(* BSIM7_8293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509448495164 ops=38984366 p=6 *)
Lemma bsim_8293_00 : halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RE0LB_1LB0RC_0LF0RA_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38984382). vm_cast_no_check (eq_refl (Some true)). Qed.
