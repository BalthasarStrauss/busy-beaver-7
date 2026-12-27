(* BSIM7_5519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9285547622934 ops=20152112 p=12 *)
Lemma bsim_5519_00 : halts (TM_from_str "1RB1LD_1RC1RG_1LA1RF_1RF1LE_1LD0LE_---0RA_0RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20152128). vm_cast_no_check (eq_refl (Some true)). Qed.
