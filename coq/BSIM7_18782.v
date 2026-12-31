(* BSIM7_18782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21984954089472 ops=24879367 p=12 *)
Lemma bsim_18782_00 : halts (TM_from_str "1RB0LG_1RC0RA_1RD1RA_1RE1LD_0LF1LA_---0LA_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24879383). vm_cast_no_check (eq_refl (Some true)). Qed.
