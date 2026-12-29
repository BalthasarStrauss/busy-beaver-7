(* BSIM7_1311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18273971628697730 ops=480745196 p=12 *)
Lemma bsim_1311_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 480745212). vm_cast_no_check (eq_refl (Some true)). Qed.
