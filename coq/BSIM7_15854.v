(* BSIM7_15854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35588125817209 ops=21409881 p=7 *)
Lemma bsim_15854_00 : halts (TM_from_str "1RB0RA_1LC1RA_0LF1RD_1RA1LE_---1LC_1LG0LA_0LD0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21409897). vm_cast_no_check (eq_refl (Some true)). Qed.
