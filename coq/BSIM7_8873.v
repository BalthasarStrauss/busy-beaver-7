(* BSIM7_8873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191975050501 ops=40876099 p=12 *)
Lemma bsim_8873_00 : halts (TM_from_str "1RB0RB_1LC1RA_1LG1LD_0RE0LF_---1RB_1LE1LG_1LD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40876115). vm_cast_no_check (eq_refl (Some true)). Qed.
