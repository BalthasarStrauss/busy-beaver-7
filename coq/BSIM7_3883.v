(* BSIM7_3883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130896766301696 ops=34666999 p=12 *)
Lemma bsim_3883_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LF1LG_0LC0LC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34667015). vm_cast_no_check (eq_refl (Some true)). Qed.
