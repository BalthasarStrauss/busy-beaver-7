(* BSIM7_6532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17796572756 ops=25681899 p=7 *)
Lemma bsim_6532_00 : halts (TM_from_str "1RB0LC_0RC0RE_0LD1LC_1LA1LF_1RB0RD_1LG---_0LB1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25681915). vm_cast_no_check (eq_refl (Some true)). Qed.
