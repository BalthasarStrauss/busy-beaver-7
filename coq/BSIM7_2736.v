(* BSIM7_2736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92948337879 ops=28507793 p=12 *)
Lemma bsim_2736_00 : halts (TM_from_str "1RB1LD_1RC---_0RD1LA_1RE0RF_1LF1RB_1RG0LE_0RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28507809). vm_cast_no_check (eq_refl (Some true)). Qed.
