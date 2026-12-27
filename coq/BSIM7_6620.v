(* BSIM7_6620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76623590335430 ops=36318767 p=12 *)
Lemma bsim_6620_00 : halts (TM_from_str "1RB0RE_1RC0LG_0LD0LG_1LG1LE_1LC1LF_1LE---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36318783). vm_cast_no_check (eq_refl (Some true)). Qed.
