(* BSIM7_13466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120694066486 ops=42133336 p=6 *)
Lemma bsim_13466_00 : halts (TM_from_str "1RB1LD_1LC1RD_1LA0LB_1LA0RE_1RF0LA_---1RG_0RC0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42133352). vm_cast_no_check (eq_refl (Some true)). Qed.
