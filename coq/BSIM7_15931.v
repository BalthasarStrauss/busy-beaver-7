(* BSIM7_15931.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201897303923473 ops=27744914 p=10 *)
Lemma bsim_15931_00 : halts (TM_from_str "1RB1RE_1LC1RF_0RE1LD_1RE0LA_1LG0LB_0RC---_1RA0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27744930). vm_cast_no_check (eq_refl (Some true)). Qed.
