(* BSIM7_8495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=183604151983803 ops=40147255 p=10 *)
Lemma bsim_8495_00 : halts (TM_from_str "1RB0LD_1RC0RB_0LC1LD_0LF1LE_1LA0LG_0RA0RG_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40147271). vm_cast_no_check (eq_refl (Some true)). Qed.
