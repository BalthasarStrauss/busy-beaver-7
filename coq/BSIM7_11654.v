(* BSIM7_11654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89671714332 ops=47007725 p=12 *)
Lemma bsim_11654_00 : halts (TM_from_str "1RB1LC_1LA---_1LD1LG_1RE0LE_0LF1RE_0LB1RG_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47007741). vm_cast_no_check (eq_refl (Some true)). Qed.
