(* BSIM7_6938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63871891339 ops=20964823 p=12 *)
Lemma bsim_6938_00 : halts (TM_from_str "1RB1LA_1LC1RF_1LD1RD_1RG0RE_1LF0LA_1LE0RC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20964839). vm_cast_no_check (eq_refl (Some true)). Qed.
