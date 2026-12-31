(* BSIM7_16370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745839934 ops=21075990 p=12 *)
Lemma bsim_16370_00 : halts (TM_from_str "1RB0RD_1LC1RA_1LA1RD_0RG0RE_1LE0LF_1RB1LF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
