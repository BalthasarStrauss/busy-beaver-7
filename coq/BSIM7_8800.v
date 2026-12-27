(* BSIM7_8800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186637229500794 ops=40548055 p=12 *)
Lemma bsim_8800_00 : halts (TM_from_str "1RB1RE_0RC1LF_1RD0RC_0LA1RG_1LF---_0LA0LF_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40548071). vm_cast_no_check (eq_refl (Some true)). Qed.
