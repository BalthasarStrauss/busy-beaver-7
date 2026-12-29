(* BSIM7_2878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26581517643 ops=26142473 p=12 *)
Lemma bsim_2878_00 : halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LA_1RE0LF_0LB1RA_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26142489). vm_cast_no_check (eq_refl (Some true)). Qed.
