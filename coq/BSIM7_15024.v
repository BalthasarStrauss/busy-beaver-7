(* BSIM7_15024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30105995009390 ops=20975843 p=6 *)
Lemma bsim_15024_00 : halts (TM_from_str "1RB1LF_0RC0RE_1LD1LG_1LE0LB_0RA0LC_1RG---_0LA0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20975859). vm_cast_no_check (eq_refl (Some true)). Qed.
