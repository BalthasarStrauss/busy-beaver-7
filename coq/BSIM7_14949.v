(* BSIM7_14949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24995835227984 ops=22239857 p=12 *)
Lemma bsim_14949_00 : halts (TM_from_str "1RB1LD_1LC1LE_1LC0LD_1LA0RG_---1LF_1RD0LB_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22239873). vm_cast_no_check (eq_refl (Some true)). Qed.
