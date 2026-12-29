(* BSIM7_12627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20648458107671 ops=21162280 p=12 *)
Lemma bsim_12627_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LD0LF_1RE0LG_1RB0RE_---1LA_1RE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21162296). vm_cast_no_check (eq_refl (Some true)). Qed.
