(* BSIM7_6017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=447636933803 ops=35475609 p=8 *)
Lemma bsim_6017_00 : halts (TM_from_str "1RB1LF_0RC0RD_0RD0RB_1LE1LG_1LD0LF_0LA1LF_0RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35475625). vm_cast_no_check (eq_refl (Some true)). Qed.
