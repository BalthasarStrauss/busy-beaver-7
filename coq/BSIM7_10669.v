(* BSIM7_10669.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=231760390678174 ops=38038095 p=12 *)
Lemma bsim_10669_00 : halts (TM_from_str "1RB1RG_1RC0LE_1LD1RF_1LB0RE_1LD1LC_---1LG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38038111). vm_cast_no_check (eq_refl (Some true)). Qed.
