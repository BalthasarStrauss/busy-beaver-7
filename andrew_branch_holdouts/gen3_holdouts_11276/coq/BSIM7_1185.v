(* BSIM7_1185.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084109 ops=88783930 p=9 *)
Lemma bsim_1185_00 : halts (TM_from_str "1RB1LA_1LA1LC_1RE1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
