(* BSIM7_858.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89048897430200 ops=41132906 p=12 *)
Lemma bsim_858_00 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41132922). vm_cast_no_check (eq_refl (Some true)). Qed.
