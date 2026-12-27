(* BSIM7_5464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139083355971211 ops=34623184 p=10 *)
Lemma bsim_5464_00 : halts (TM_from_str "1RB1RG_1LC0LD_---0LD_1LE0RD_1LF1LF_1RA0LB_0RA0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34623200). vm_cast_no_check (eq_refl (Some true)). Qed.
