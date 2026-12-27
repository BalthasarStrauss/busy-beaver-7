(* BSIM7_5571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891314434216 ops=26154522 p=12 *)
Lemma bsim_5571_00 : halts (TM_from_str "1RB1RC_1RC0RG_0RD1LD_1LE0RA_1LF---_1RF0LG_0LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26154538). vm_cast_no_check (eq_refl (Some true)). Qed.
