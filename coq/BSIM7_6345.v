(* BSIM7_6345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91623449059009 ops=34113024 p=7 *)
Lemma bsim_6345_00 : halts (TM_from_str "1RB1LB_0LC1RD_0RD0RB_1RE0LD_1LA0RF_0RB1RG_0LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.
