(* BSIM7_4542.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50592671842 ops=23468449 p=8 *)
Lemma bsim_4542_00 : halts (TM_from_str "1RB0RA_1RC1LB_1LD1RA_1LA1LE_---1LF_1RE1RG_1LD0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23468465). vm_cast_no_check (eq_refl (Some true)). Qed.
