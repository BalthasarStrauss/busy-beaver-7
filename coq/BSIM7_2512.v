(* BSIM7_2512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106887837550088 ops=34546042 p=12 *)
Lemma bsim_2512_00 : halts (TM_from_str "1RB0RE_1LC0RG_---1LD_1LE0LB_1RA0LF_0RD1LG_1LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34546058). vm_cast_no_check (eq_refl (Some true)). Qed.
