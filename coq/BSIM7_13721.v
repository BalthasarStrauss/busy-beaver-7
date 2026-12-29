(* BSIM7_13721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86344154312 ops=21084392 p=12 *)
Lemma bsim_13721_00 : halts (TM_from_str "1RB0LE_1LC1RB_0RE1LD_1RA0LA_0LG1LF_1RF0RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21084408). vm_cast_no_check (eq_refl (Some true)). Qed.
