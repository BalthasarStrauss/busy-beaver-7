(* BSIM7_11693.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9790445825106 ops=21242194 p=8 *)
Lemma bsim_11693_00 : halts (TM_from_str "1RB1LG_0LC1RF_1LD1RC_---0LE_1LA1RB_0RB1LE_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21242210). vm_cast_no_check (eq_refl (Some true)). Qed.
