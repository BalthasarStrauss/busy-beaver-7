(* BSIM7_18505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101741504054 ops=22908173 p=12 *)
Lemma bsim_18505_00 : halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0LE0RE_0LB0RA_1RD1RC_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22908189). vm_cast_no_check (eq_refl (Some true)). Qed.
