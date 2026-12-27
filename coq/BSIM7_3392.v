(* BSIM7_3392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2863397849395 ops=38896930 p=8 *)
Lemma bsim_3392_00 : halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0RB_0LF1LF_1LA0RG_0RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38896946). vm_cast_no_check (eq_refl (Some true)). Qed.
