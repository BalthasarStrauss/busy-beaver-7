(* BSIM7_7026.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7026) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14135116457178 ops=32768008 p=12 *)
Lemma bsim_7026_00 : halts (TM_from_str "1RB1LF_0RC1RG_1RD1RB_1RE0RA_1LF---_1RG0LA_1RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32768024). vm_cast_no_check (eq_refl (Some true)). Qed.
