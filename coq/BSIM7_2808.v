(* BSIM7_2808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1384978918692 ops=35223108 p=6 *)
Lemma bsim_2808_00 : halts (TM_from_str "1RB0LE_0RC0RF_1LD0LA_1LA0LD_0LD1LB_1RG0RA_1LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35223124). vm_cast_no_check (eq_refl (Some true)). Qed.
