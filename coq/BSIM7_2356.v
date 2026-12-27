(* BSIM7_2356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28731005810632 ops=32743847 p=12 *)
Lemma bsim_2356_00 : halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1LA1LC_1LD1RE_1RG1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.
