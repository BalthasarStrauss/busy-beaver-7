(* BSIM7_14616.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10270528157709 ops=25436876 p=6 *)
Lemma bsim_14616_00 : halts (TM_from_str "1RB0LD_1RC0RA_0RD0RB_1LE1RG_1LB0LF_0RG1LA_0LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25436892). vm_cast_no_check (eq_refl (Some true)). Qed.
