(* BSIM7_9521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203143911372797 ops=42626953 p=12 *)
Lemma bsim_9521_00 : halts (TM_from_str "1RB1LE_0RC0LA_1LD1RF_1LD1RB_1RC0LE_0RG---_0LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42626969). vm_cast_no_check (eq_refl (Some true)). Qed.
