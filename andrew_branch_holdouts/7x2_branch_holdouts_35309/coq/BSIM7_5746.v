(* BSIM7_5746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019798409 ops=88783930 p=9 *)
Lemma bsim_5746_00 : halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LG_1LA0RF_1LD1RF_1RB1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
