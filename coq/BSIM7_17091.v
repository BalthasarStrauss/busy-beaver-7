(* BSIM7_17091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100531630167 ops=23614705 p=9 *)
Lemma bsim_17091_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD---_0LE1LG_0LB1RE_1RB0RF_1RF1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23614721). vm_cast_no_check (eq_refl (Some true)). Qed.
