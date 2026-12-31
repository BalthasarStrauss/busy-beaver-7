(* BSIM7_17928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26026824151 ops=23546212 p=8 *)
Lemma bsim_17928_00 : halts (TM_from_str "1RB0LG_1LC1LE_0RE1LD_1LA0LB_1RA0RF_1RA1RF_---0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23546228). vm_cast_no_check (eq_refl (Some true)). Qed.
