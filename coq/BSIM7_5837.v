(* BSIM7_5837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180056854733214 ops=34423365 p=12 *)
Lemma bsim_5837_00 : halts (TM_from_str "1RB0LA_0RC0RG_1RD1RE_1LA0LD_1LF0RA_0LA1LF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34423381). vm_cast_no_check (eq_refl (Some true)). Qed.
