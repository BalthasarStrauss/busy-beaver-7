(* BSIM7_12282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17677642876 ops=24759713 p=7 *)
Lemma bsim_12282_00 : halts (TM_from_str "1RB0RB_1LC0RA_1LF0LD_0LE1LG_1LA1LB_0LE0LE_1LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24759729). vm_cast_no_check (eq_refl (Some true)). Qed.
