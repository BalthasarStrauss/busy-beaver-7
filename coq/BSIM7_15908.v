(* BSIM7_15908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29404270334202 ops=27671040 p=12 *)
Lemma bsim_15908_00 : halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_0LF1LE_1RB1LA_1LC0LG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27671056). vm_cast_no_check (eq_refl (Some true)). Qed.
