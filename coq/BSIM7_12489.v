(* BSIM7_12489.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=205772911805903 ops=27438877 p=12 *)
Lemma bsim_12489_00 : halts (TM_from_str "1RB1RG_1LC0LA_1RF0LD_1LE0LB_0LB---_1LG0RF_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27438893). vm_cast_no_check (eq_refl (Some true)). Qed.
