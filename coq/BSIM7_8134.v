(* BSIM7_8134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=276998667842 ops=36254047 p=12 *)
Lemma bsim_8134_00 : halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_0LB1RA_0RA1RC_1RD0LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36254063). vm_cast_no_check (eq_refl (Some true)). Qed.
