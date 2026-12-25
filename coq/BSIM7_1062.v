(* BSIM7_1062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=394790053884518 ops=97085836 p=12 *)
Lemma bsim_1062_00 : halts (TM_from_str "1RB1LE_1RC0RG_0RD0LF_1LE0RC_0LA0LE_1RF1RB_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 97085852). vm_cast_no_check (eq_refl (Some true)). Qed.
