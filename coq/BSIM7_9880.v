(* BSIM7_9880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132850805616267 ops=43247572 p=6 *)
Lemma bsim_9880_00 : halts (TM_from_str "1RB1RF_1LC0RF_1RF0LD_0LE0LA_1LC1LA_0RA1RG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43247588). vm_cast_no_check (eq_refl (Some true)). Qed.
