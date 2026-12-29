(* BSIM7_7816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19615646472332406 ops=484549618 p=12 *)
Lemma bsim_7816_00 : halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_0RE1RF_0LF0LC_1RA---_1RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 484549634). vm_cast_no_check (eq_refl (Some true)). Qed.
