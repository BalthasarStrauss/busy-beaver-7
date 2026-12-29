(* BSIM7_5656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824192 ops=88783930 p=9 *)
Lemma bsim_5656_00 : halts (TM_from_str "1RB0LD_1LC0RF_---1RD_1RB1LE_1LA1LE_0LC0RG_1LA1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
