(* BSIM7_2138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147279488722762 ops=30293332 p=12 *)
Lemma bsim_2138_00 : halts (TM_from_str "1RB1LG_1LC1LD_1LE0LD_1LC1RF_1LA---_1RB0RF_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30293348). vm_cast_no_check (eq_refl (Some true)). Qed.
