(* BSIM7_8343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57115375792 ops=39144306 p=8 *)
Lemma bsim_8343_00 : halts (TM_from_str "1RB0LB_1LC0RE_1RG1LD_1LE0LA_1RB0LF_1RA1LG_---1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39144322). vm_cast_no_check (eq_refl (Some true)). Qed.
