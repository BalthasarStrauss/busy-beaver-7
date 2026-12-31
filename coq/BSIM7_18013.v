(* BSIM7_18013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17352397164623 ops=20334725 p=10 *)
Lemma bsim_18013_00 : halts (TM_from_str "1RB1RE_0RC0RD_0LD---_1RE0LF_1RF1RG_1LD1LF_1RE0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20334741). vm_cast_no_check (eq_refl (Some true)). Qed.
