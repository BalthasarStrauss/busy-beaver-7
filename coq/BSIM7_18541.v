(* BSIM7_18541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184489538873 ops=22730682 p=10 *)
Lemma bsim_18541_00 : halts (TM_from_str "1RB0LF_1RC0RG_0LC1RD_1RE---_1LA0RE_1LA0LA_1RB1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.
