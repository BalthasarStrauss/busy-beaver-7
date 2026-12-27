(* BSIM7_1991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130137623448 ops=28732500 p=12 *)
Lemma bsim_1991_00 : halts (TM_from_str "1RB1RE_1LC0LD_1LE1LD_1LB1LF_0RF0LG_1RG1RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28732516). vm_cast_no_check (eq_refl (Some true)). Qed.
