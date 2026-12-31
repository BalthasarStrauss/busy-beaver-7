(* BSIM7_17159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27945747953904 ops=23840989 p=12 *)
Lemma bsim_17159_00 : halts (TM_from_str "1RB1LD_0RC---_1LD0RG_1LE0LC_0LA0LF_0LG0RF_1RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23841005). vm_cast_no_check (eq_refl (Some true)). Qed.
