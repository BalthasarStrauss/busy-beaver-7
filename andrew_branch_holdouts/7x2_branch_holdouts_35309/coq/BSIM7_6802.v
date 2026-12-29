(* BSIM7_6802.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11449760509 ops=211157958 p=12 *)
Lemma bsim_6802_00 : halts (TM_from_str "1RB0LA_1RC1RG_0RD1RF_1LE0RF_1LA1LC_1LE1RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 211157974). vm_cast_no_check (eq_refl (Some true)). Qed.
