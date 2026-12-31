(* BSIM7_16979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72302059142036 ops=20785574 p=10 *)
Lemma bsim_16979_00 : halts (TM_from_str "1RB---_0RC0LD_0RD0LE_1RE1LB_1LD1RF_0RG0RA_0RC0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20785590). vm_cast_no_check (eq_refl (Some true)). Qed.
