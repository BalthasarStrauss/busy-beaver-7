(* BSIM7_7519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56791382359 ops=23478881 p=12 *)
Lemma bsim_7519_00 : halts (TM_from_str "1RB0RF_1RC0RA_1LD1RG_1LE1LD_1RA1LG_---0LA_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23478897). vm_cast_no_check (eq_refl (Some true)). Qed.
