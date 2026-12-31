(* BSIM7_16321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34320452944714 ops=21309277 p=12 *)
Lemma bsim_16321_00 : halts (TM_from_str "1RB1LF_1RC0LG_0RD0RC_0LE1LB_0LA1LA_1LD0RE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21309293). vm_cast_no_check (eq_refl (Some true)). Qed.
