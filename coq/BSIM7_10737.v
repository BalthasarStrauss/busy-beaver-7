(* BSIM7_10737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208254830386487 ops=45022726 p=12 *)
Lemma bsim_10737_00 : halts (TM_from_str "1RB1RE_0RC0LC_1LD1RE_1RE0LF_1LB0RE_1RA1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45022742). vm_cast_no_check (eq_refl (Some true)). Qed.
