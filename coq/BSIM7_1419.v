(* BSIM7_1419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49702056055 ops=22379501 p=12 *)
Lemma bsim_1419_00 : halts (TM_from_str "1RB1RE_0LC1RA_---1LD_0LE0LA_0RA0LF_1LG1RB_1LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
