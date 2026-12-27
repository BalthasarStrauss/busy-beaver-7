(* BSIM7_8061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75848554680 ops=30036508 p=12 *)
Lemma bsim_8061_00 : halts (TM_from_str "1RB1RF_1LC1RA_0LE0LD_0RC---_1LF0LG_0RA1LE_1LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30036524). vm_cast_no_check (eq_refl (Some true)). Qed.
