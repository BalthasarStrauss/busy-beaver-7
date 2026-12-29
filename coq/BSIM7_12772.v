(* BSIM7_12772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63881676698 ops=20964823 p=12 *)
Lemma bsim_12772_00 : halts (TM_from_str "1RB1LA_1LC0LC_1LD1RD_1RF0RE_1LE0LA_0RG0RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20964839). vm_cast_no_check (eq_refl (Some true)). Qed.
