(* BSIM7_9198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51500944548 ops=37979442 p=10 *)
Lemma bsim_9198_00 : halts (TM_from_str "1RB0LE_1LC0RF_1RD0RC_1LA1RA_0LD0LA_1RG---_1RD1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37979458). vm_cast_no_check (eq_refl (Some true)). Qed.
