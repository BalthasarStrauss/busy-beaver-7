(* BSIM7_13061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2077134255820 ops=32915304 p=8 *)
Lemma bsim_13061_00 : halts (TM_from_str "1RB0LC_1RC1LF_0RD1RF_1LE0RF_1LA0RG_0LA1RD_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32915320). vm_cast_no_check (eq_refl (Some true)). Qed.
