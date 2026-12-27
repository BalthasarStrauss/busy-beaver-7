(* BSIM7_10727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234931743924 ops=44922244 p=12 *)
Lemma bsim_10727_00 : halts (TM_from_str "1RB0RE_1LC1RF_---1LD_1RE1RD_1LF1RA_0LA1LG_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44922260). vm_cast_no_check (eq_refl (Some true)). Qed.
