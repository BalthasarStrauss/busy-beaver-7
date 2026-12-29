(* BSIM7_13105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186637322708829 ops=39365191 p=12 *)
Lemma bsim_13105_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA0RD_1LC1LG_0LF1LD_1LA0LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39365207). vm_cast_no_check (eq_refl (Some true)). Qed.
