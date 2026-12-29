(* BSIM7_1134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084110 ops=88783930 p=9 *)
Lemma bsim_1134_00 : halts (TM_from_str "1RB1LA_1LA1LC_0RD1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
