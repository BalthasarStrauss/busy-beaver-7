(* BSIM7_5110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38156787117178 ops=23755300 p=12 *)
Lemma bsim_5110_00 : halts (TM_from_str "1RB1LF_1RC1LE_1LD0RA_1LB0LD_1LG0LB_0RC---_1LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23755316). vm_cast_no_check (eq_refl (Some true)). Qed.
