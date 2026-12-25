(* BSIM7_238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=407882091130617 ops=72506027 p=12 *)
Lemma bsim_238_00 : halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_1LB0LA_1LF---_1RG1RF_1LG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72506043). vm_cast_no_check (eq_refl (Some true)). Qed.
