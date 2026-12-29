(* BSIM7_14191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35302693334783 ops=24395256 p=10 *)
Lemma bsim_14191_00 : halts (TM_from_str "1RB1LB_1LC0RE_1LC0LD_1LA1LG_1RB0RF_1RA1RC_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24395272). vm_cast_no_check (eq_refl (Some true)). Qed.
