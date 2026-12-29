(* BSIM7_14498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211738976137673 ops=20772210 p=12 *)
Lemma bsim_14498_00 : halts (TM_from_str "1RB---_1RC0RE_0RD1LC_1LA0LG_1LF1RB_0LD0LB_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20772226). vm_cast_no_check (eq_refl (Some true)). Qed.
