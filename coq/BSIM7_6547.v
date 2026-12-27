(* BSIM7_6547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3653125381562 ops=28273535 p=6 *)
Lemma bsim_6547_00 : halts (TM_from_str "1RB1RA_1RC0RA_1LD0LE_1LG1LC_1LB0LF_1RC0LB_1LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 28273551). vm_cast_no_check (eq_refl (Some true)). Qed.
