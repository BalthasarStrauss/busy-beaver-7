(* BSIM7_2482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110632561961 ops=34218711 p=4 *)
Lemma bsim_2482_00 : halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_1LE1LF_0RF0LE_0LB0LG_0LC---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 34218727). vm_cast_no_check (eq_refl (Some true)). Qed.
