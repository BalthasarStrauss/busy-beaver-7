(* BSIM7_13255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177167275886 ops=38995161 p=6 *)
Lemma bsim_13255_00 : halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_1LB0LD_1LF0RA_1RG0RF_---1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38995177). vm_cast_no_check (eq_refl (Some true)). Qed.
