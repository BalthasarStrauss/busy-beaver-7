(* BSIM7_4690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67225272075 ops=29009392 p=12 *)
Lemma bsim_4690_00 : halts (TM_from_str "1RB0RD_1RC1RA_1LA0RB_0LG0LE_1LF1RF_1LD1LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29009408). vm_cast_no_check (eq_refl (Some true)). Qed.
