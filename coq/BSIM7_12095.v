(* BSIM7_12095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27206958581306 ops=22333624 p=12 *)
Lemma bsim_12095_00 : halts (TM_from_str "1RB0LD_1LC0LC_0LA0RA_1LE0LG_1RF1LB_1RD0RF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22333640). vm_cast_no_check (eq_refl (Some true)). Qed.
