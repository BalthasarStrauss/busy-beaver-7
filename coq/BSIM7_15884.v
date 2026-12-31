(* BSIM7_15884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72078730078773 ops=24729177 p=12 *)
Lemma bsim_15884_00 : halts (TM_from_str "1RB1LD_1RC0RG_1RD0RF_1RE0LD_1LA0RA_1RA1RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24729193). vm_cast_no_check (eq_refl (Some true)). Qed.
