(* BSIM7_18522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5417919368060 ops=20206752 p=12 *)
Lemma bsim_18522_00 : halts (TM_from_str "1RB0RE_0RC0RA_1LD1RG_1LA1RE_1RA0LF_1LD1LA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20206768). vm_cast_no_check (eq_refl (Some true)). Qed.
