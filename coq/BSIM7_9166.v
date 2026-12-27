(* BSIM7_9166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586313291772 ops=32465851 p=12 *)
Lemma bsim_9166_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_1LE---_0RA1RB_1LG0LC_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32465867). vm_cast_no_check (eq_refl (Some true)). Qed.
