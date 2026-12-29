(* BSIM7_7424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12726464549214834 ops=311628424 p=12 *)
Lemma bsim_7424_00 : halts (TM_from_str "1RB---_1RC0LA_0LD0RC_1RB1RE_1LF1LC_1LB0LG_0LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 311628440). vm_cast_no_check (eq_refl (Some true)). Qed.
