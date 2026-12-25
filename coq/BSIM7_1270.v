(* BSIM7_1270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43778272824948 ops=20798234 p=12 *)
Lemma bsim_1270_00 : halts (TM_from_str "1RB1RC_1LA1LG_0RA1RD_1RE0RC_1LF---_0RB0LF_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20798250). vm_cast_no_check (eq_refl (Some true)). Qed.
