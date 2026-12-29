(* BSIM7_7742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12320680362 ops=474727099 p=12 *)
Lemma bsim_7742_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1RE1LF_---1LA_1RF0LC_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 474727115). vm_cast_no_check (eq_refl (Some true)). Qed.
