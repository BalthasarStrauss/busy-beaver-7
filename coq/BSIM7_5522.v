(* BSIM7_5522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63811734929 ops=20399228 p=10 *)
Lemma bsim_5522_00 : halts (TM_from_str "1RB0RG_0RC0RD_1LA0RF_1LD1LE_0RE0LF_1RA1LF_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20399244). vm_cast_no_check (eq_refl (Some true)). Qed.
