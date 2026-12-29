(* BSIM7_5592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824191 ops=88783930 p=9 *)
Lemma bsim_5592_00 : halts (TM_from_str "1RB0LC_1LC0RE_0RG1LD_1LA1LD_1LC0RF_1LA1RF_0LA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
