(* BSIM7_4916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108377196185 ops=26175859 p=12 *)
Lemma bsim_4916_00 : halts (TM_from_str "1RB0RC_1LA0RE_0RG0LD_1LE---_0LF1RG_1RA0LA_1LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26175875). vm_cast_no_check (eq_refl (Some true)). Qed.
