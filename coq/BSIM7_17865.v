(* BSIM7_17865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155689136903968 ops=25003224 p=12 *)
Lemma bsim_17865_00 : halts (TM_from_str "1RB0LB_1LC0RF_1LE0LD_0LB1LG_1LA1LC_1RA1LF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25003240). vm_cast_no_check (eq_refl (Some true)). Qed.
