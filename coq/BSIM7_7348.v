(* BSIM7_7348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=291648008911 ops=20076720 p=11 *)
Lemma bsim_7348_00 : halts (TM_from_str "1RB1LD_1LC0LC_1LE0RA_1RE0LG_1RC0LF_0LD0RE_1LB---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 20076736). vm_cast_no_check (eq_refl (Some true)). Qed.
