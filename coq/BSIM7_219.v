(* BSIM7_219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=266653205527879 ops=90863688 p=10 *)
Lemma bsim_219_00 : halts (TM_from_str "1RB1RE_1LC0LE_1RA1LD_0RE0LF_1RG1RC_1LD0LC_0RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 90863704). vm_cast_no_check (eq_refl (Some true)). Qed.
