(* BSIM7_14548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68337736838 ops=25233859 p=12 *)
Lemma bsim_14548_00 : halts (TM_from_str "1RB0RD_1LC1LD_1LA1LC_1RG1LE_0RE1RF_---0LB_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25233875). vm_cast_no_check (eq_refl (Some true)). Qed.
