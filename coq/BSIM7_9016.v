(* BSIM7_9016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922053394471 ops=41384087 p=8 *)
Lemma bsim_9016_00 : halts (TM_from_str "1RB0RF_0LC0LC_1LD1LB_1RE0RE_1RA0LF_1LC1RG_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384103). vm_cast_no_check (eq_refl (Some true)). Qed.
