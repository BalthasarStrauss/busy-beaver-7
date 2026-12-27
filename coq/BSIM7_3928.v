(* BSIM7_3928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27268917666 ops=24296206 p=12 *)
Lemma bsim_3928_00 : halts (TM_from_str "1RB0LE_1LC1LE_1RG0RD_1LF1RE_1RD0LB_---1LA_1LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24296222). vm_cast_no_check (eq_refl (Some true)). Qed.
