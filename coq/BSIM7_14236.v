(* BSIM7_14236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70366751898838 ops=21561084 p=9 *)
Lemma bsim_14236_00 : halts (TM_from_str "1RB0LD_1RC1RB_0RD1RF_0LE1LF_1LA0RG_1LE0LA_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21561100). vm_cast_no_check (eq_refl (Some true)). Qed.
