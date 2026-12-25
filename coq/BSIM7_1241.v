(* BSIM7_1241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67959394432 ops=22316822 p=12 *)
Lemma bsim_1241_00 : halts (TM_from_str "1RB0RC_1LC1LE_0LD1LC_1LE1LA_1RF1RG_---0RE_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22316838). vm_cast_no_check (eq_refl (Some true)). Qed.
