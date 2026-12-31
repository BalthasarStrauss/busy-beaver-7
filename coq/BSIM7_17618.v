(* BSIM7_17618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214181334267 ops=24843723 p=12 *)
Lemma bsim_17618_00 : halts (TM_from_str "1RB0LC_0RC1RA_1LD1RG_0LE1LA_0RA0LF_0RC0LD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24843739). vm_cast_no_check (eq_refl (Some true)). Qed.
