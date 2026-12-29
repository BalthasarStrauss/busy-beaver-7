(* BSIM7_14082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108265188558 ops=23556242 p=12 *)
Lemma bsim_14082_00 : halts (TM_from_str "1RB0RF_1LC1LG_1LA1LD_1RE1LF_---0LA_1LB1RA_0LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23556258). vm_cast_no_check (eq_refl (Some true)). Qed.
