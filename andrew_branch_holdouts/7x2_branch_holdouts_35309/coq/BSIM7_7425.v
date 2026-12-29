(* BSIM7_7425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12726464549214838 ops=311628424 p=12 *)
Lemma bsim_7425_00 : halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 311628440). vm_cast_no_check (eq_refl (Some true)). Qed.
