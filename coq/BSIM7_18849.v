(* BSIM7_18849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41677416000 ops=25159485 p=6 *)
Lemma bsim_18849_00 : halts (TM_from_str "1RB---_1LC1LF_1LE0LD_1LC0LB_1RF1LC_0LG0RF_0RE0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25159501). vm_cast_no_check (eq_refl (Some true)). Qed.
