(* BSIM7_10559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66802923834499 ops=22612026 p=6 *)
Lemma bsim_10559_00 : halts (TM_from_str "1RB0LD_0RC1LB_0RD0RG_1LD0LE_1LF---_1RC1LC_1RC0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22612042). vm_cast_no_check (eq_refl (Some true)). Qed.
