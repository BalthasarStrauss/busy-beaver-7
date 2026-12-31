(* BSIM7_15719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17511111033 ops=27208408 p=12 *)
Lemma bsim_15719_00 : halts (TM_from_str "1RB---_0RC0LF_1RD0LF_0RE0RG_1LF0RA_1LG0RE_0LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27208424). vm_cast_no_check (eq_refl (Some true)). Qed.
