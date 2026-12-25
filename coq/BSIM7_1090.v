(* BSIM7_1090.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1090) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84832555666933 ops=20931100 p=12 *)
Lemma bsim_1090_00 : halts (TM_from_str "1RB---_1LC0RD_1RA1LD_1LE1RD_0LF1RB_0LG0LB_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20931116). vm_cast_no_check (eq_refl (Some true)). Qed.
