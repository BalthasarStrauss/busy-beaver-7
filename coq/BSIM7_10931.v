(* BSIM7_10931.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=435750960525310 ops=46131729 p=10 *)
Lemma bsim_10931_00 : halts (TM_from_str "1RB0LE_1LC1RC_1LD0RC_1LA0LA_1LF1RD_0LB1LG_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46131745). vm_cast_no_check (eq_refl (Some true)). Qed.
