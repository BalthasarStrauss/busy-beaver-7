(* BSIM7_3640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429326831775 ops=39984846 p=12 *)
Lemma bsim_3640_00 : halts (TM_from_str "1RB1LD_0RC0LE_1LD1RG_1LE---_0LA0LF_0RC0RA_1LF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39984862). vm_cast_no_check (eq_refl (Some true)). Qed.
