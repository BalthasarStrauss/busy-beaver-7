(* BSIM7_4799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94471562398716 ops=26519231 p=12 *)
Lemma bsim_4799_00 : halts (TM_from_str "1RB0RD_1LC0RC_1LF0LD_1RE1LD_1RA1RF_0RG1LC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26519247). vm_cast_no_check (eq_refl (Some true)). Qed.
