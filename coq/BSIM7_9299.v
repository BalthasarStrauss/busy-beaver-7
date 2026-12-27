(* BSIM7_9299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=188365174411 ops=41718288 p=12 *)
Lemma bsim_9299_00 : halts (TM_from_str "1RB1RA_1LC0RE_1LE1LD_1LC0LA_1RF0LG_---0RA_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41718304). vm_cast_no_check (eq_refl (Some true)). Qed.
