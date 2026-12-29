(* BSIM7_7814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26154194896275980 ops=484549618 p=12 *)
Lemma bsim_7814_00 : halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1LA0LD_0RC1RF_1RA---_1RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 484549634). vm_cast_no_check (eq_refl (Some true)). Qed.
