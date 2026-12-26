(* BSIM7_1557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101670731310 ops=22908173 p=12 *)
Lemma bsim_1557_00 : halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0LE0RE_0LB0RA_1RD1RC_1RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22908189). vm_cast_no_check (eq_refl (Some true)). Qed.
