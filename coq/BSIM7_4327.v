(* BSIM7_4327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132602862369083 ops=27689247 p=10 *)
Lemma bsim_4327_00 : halts (TM_from_str "1RB0LB_0RC1RG_0LD0RC_1LE---_1LF0LC_1LA1LB_1LA0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27689263). vm_cast_no_check (eq_refl (Some true)). Qed.
