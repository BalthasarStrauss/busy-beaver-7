(* BSIM7_5535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824203 ops=88783828 p=9 *)
Lemma bsim_5535_00 : halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1LA1RD_1RE1LF_1LA1LF_1LB0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783844). vm_cast_no_check (eq_refl (Some true)). Qed.
