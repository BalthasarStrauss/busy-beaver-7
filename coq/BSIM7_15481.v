(* BSIM7_15481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15070567926899 ops=22945216 p=12 *)
Lemma bsim_15481_00 : halts (TM_from_str "1RB1LC_1LA0RA_0LD---_1LB1LE_1RF1LD_1LE0RG_0LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22945232). vm_cast_no_check (eq_refl (Some true)). Qed.
