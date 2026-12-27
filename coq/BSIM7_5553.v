(* BSIM7_5553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8603313283971 ops=23566039 p=8 *)
Lemma bsim_5553_00 : halts (TM_from_str "1RB0RD_0RC0LC_1LA1LD_1RG1LE_0LF---_1LB0LF_0RA0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23566055). vm_cast_no_check (eq_refl (Some true)). Qed.
