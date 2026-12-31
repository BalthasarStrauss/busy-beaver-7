(* BSIM7_18004.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18004) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24835307010927 ops=21153682 p=12 *)
Lemma bsim_18004_00 : halts (TM_from_str "1RB1LC_1RC0LG_1LD1RG_0LF1LE_---1LF_0LA1LA_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21153698). vm_cast_no_check (eq_refl (Some true)). Qed.
