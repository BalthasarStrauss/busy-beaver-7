(* BSIM7_251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198567113466945 ops=52943843 p=10 *)
Lemma bsim_251_00 : halts (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LA1LE_0RG1RF_0RB0RA_---1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 52943859). vm_cast_no_check (eq_refl (Some true)). Qed.
