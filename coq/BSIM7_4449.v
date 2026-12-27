(* BSIM7_4449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=273972418352 ops=27346448 p=10 *)
Lemma bsim_4449_00 : halts (TM_from_str "1RB0LE_1LC0RF_1LE0LD_0LB---_1LA1LG_0RB1LA_1LB0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27346464). vm_cast_no_check (eq_refl (Some true)). Qed.
