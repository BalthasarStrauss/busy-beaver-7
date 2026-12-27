(* BSIM7_2353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28731005810632 ops=32743847 p=12 *)
Lemma bsim_2353_00 : halts (TM_from_str "1RB0LC_1RC1LF_1LD1RC_1LA1LE_1LD0RA_1RG1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.
