(* BSIM7_8896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42364791853401 ops=40963927 p=12 *)
Lemma bsim_8896_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LE1LD_0LB1LF_0LF---_1LG0LB_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40963943). vm_cast_no_check (eq_refl (Some true)). Qed.
