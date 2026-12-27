(* BSIM7_3472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14122546858042 ops=20909302 p=12 *)
Lemma bsim_3472_00 : halts (TM_from_str "1RB1LE_0RC1RE_0RD---_1LD1LA_1RG0LF_1RE0LE_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20909318). vm_cast_no_check (eq_refl (Some true)). Qed.
