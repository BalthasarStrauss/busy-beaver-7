(* BSIM7_5896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148100344022 ops=88783930 p=9 *)
Lemma bsim_5896_00 : halts (TM_from_str "1RB1RF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_0LC1LG_---0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
