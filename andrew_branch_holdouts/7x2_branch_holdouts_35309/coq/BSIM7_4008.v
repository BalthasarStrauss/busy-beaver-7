(* BSIM7_4008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112824672419506 ops=38265262 p=12 *)
Lemma bsim_4008_00 : halts (TM_from_str "1RB0LF_0RC0LC_1LD1RE_1RE1LA_1LB0RE_0LG---_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38265278). vm_cast_no_check (eq_refl (Some true)). Qed.
