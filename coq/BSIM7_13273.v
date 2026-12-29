(* BSIM7_13273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737681296128 ops=40894571 p=8 *)
Lemma bsim_13273_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_0RE1LG_1LB1LA_0RD1RA_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40894587). vm_cast_no_check (eq_refl (Some true)). Qed.
