(* BSIM7_14448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1911656914407 ops=23372618 p=4 *)
Lemma bsim_14448_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LD0RG_1LA0LA_0LF1RA_0RG---_1RB1RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23372634). vm_cast_no_check (eq_refl (Some true)). Qed.
