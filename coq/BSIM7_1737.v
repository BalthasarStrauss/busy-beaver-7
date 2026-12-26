(* BSIM7_1737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70144660906 ops=25633862 p=12 *)
Lemma bsim_1737_00 : halts (TM_from_str "1RB0RF_1RC1RE_0LD1LA_0RE1LD_1RA1LF_0RG0LE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
