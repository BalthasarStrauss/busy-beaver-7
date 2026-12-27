(* BSIM7_7072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112824672419512 ops=38265262 p=12 *)
Lemma bsim_7072_00 : halts (TM_from_str "1RB0LF_0RC0LC_1LD1RE_1RE1LA_1LB0RE_1LG---_1RG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38265278). vm_cast_no_check (eq_refl (Some true)). Qed.
