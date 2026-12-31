(* BSIM7_17488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57082921235278 ops=23848832 p=10 *)
Lemma bsim_17488_00 : halts (TM_from_str "1RB1LC_0RC1RG_1RD0LF_1LE0RA_0LA0LE_1RG1RB_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23848848). vm_cast_no_check (eq_refl (Some true)). Qed.
