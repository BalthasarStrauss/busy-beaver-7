(* BSIM7_9901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191712576195889 ops=43277677 p=10 *)
Lemma bsim_9901_00 : halts (TM_from_str "1RB1LG_0RC0LE_1RD0RF_1LE0RD_1LF1LD_0RA0LA_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43277693). vm_cast_no_check (eq_refl (Some true)). Qed.
