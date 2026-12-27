(* BSIM7_8702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103859787247360 ops=40425895 p=12 *)
Lemma bsim_8702_00 : halts (TM_from_str "1RB1LF_1LC0RA_1LD0LB_0LE0LG_1RF1LB_0RB---_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40425911). vm_cast_no_check (eq_refl (Some true)). Qed.
