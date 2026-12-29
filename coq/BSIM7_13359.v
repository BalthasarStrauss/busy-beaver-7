(* BSIM7_13359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156113797526 ops=26889111 p=12 *)
Lemma bsim_13359_00 : halts (TM_from_str "1RB1LG_1LC0RB_0LF0LD_1LE0LG_1LA1RF_0RA0LA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26889127). vm_cast_no_check (eq_refl (Some true)). Qed.
