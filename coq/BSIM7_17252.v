(* BSIM7_17252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46470369224 ops=23945657 p=12 *)
Lemma bsim_17252_00 : halts (TM_from_str "1RB1RG_1LC1RF_1RE1LD_0LC0LE_1RB1LA_0RG1LD_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23945673). vm_cast_no_check (eq_refl (Some true)). Qed.
