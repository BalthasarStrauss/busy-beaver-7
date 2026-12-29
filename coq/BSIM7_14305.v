(* BSIM7_14305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123307615870 ops=24882514 p=10 *)
Lemma bsim_14305_00 : halts (TM_from_str "1RB1LG_1LC1LE_1RE0LD_1LA1LD_1RC0RF_1RA1LC_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882530). vm_cast_no_check (eq_refl (Some true)). Qed.
