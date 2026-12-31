(* BSIM7_16262.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186824940 ops=21076229 p=12 *)
Lemma bsim_16262_00 : halts (TM_from_str "1RB1LA_0LA1RC_1RB0RD_0RG0RE_1LE1LF_1RD1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076245). vm_cast_no_check (eq_refl (Some true)). Qed.
