(* BSIM7_14799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22629430894 ops=25545184 p=12 *)
Lemma bsim_14799_00 : halts (TM_from_str "1RB1LC_0RC0LC_1RD0LA_0LE1RC_1RB1LF_0LE1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25545200). vm_cast_no_check (eq_refl (Some true)). Qed.
