(* BSIM7_7205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77186038684597 ops=36252458 p=7 *)
Lemma bsim_7205_00 : halts (TM_from_str "1RB1RA_1LC0RA_---0RD_1LF1LE_1LD0LD_0RF1LG_1LA0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 36252474). vm_cast_no_check (eq_refl (Some true)). Qed.
