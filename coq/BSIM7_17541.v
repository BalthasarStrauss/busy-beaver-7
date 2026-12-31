(* BSIM7_17541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50370077983667 ops=21400683 p=7 *)
Lemma bsim_17541_00 : halts (TM_from_str "1RB0LF_0LC0RF_1LA0LD_1LE0LG_1LB1LA_0RE0RB_1LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21400699). vm_cast_no_check (eq_refl (Some true)). Qed.
