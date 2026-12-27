(* BSIM7_9623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84727114276067 ops=25216847 p=12 *)
Lemma bsim_9623_00 : halts (TM_from_str "1RB1LE_1LB0RC_0RE1RD_1LD0LA_0LF1RF_1RG0LD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.
