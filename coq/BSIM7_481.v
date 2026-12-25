(* BSIM7_481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43753777080978 ops=84850331 p=12 *)
Lemma bsim_481_00 : halts (TM_from_str "1RB0RF_1LB1RC_1LA1LD_0RF0LE_1LD1LG_1RB1RA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 84850347). vm_cast_no_check (eq_refl (Some true)). Qed.
