(* BSIM7_5249.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35285115546246 ops=27671040 p=12 *)
Lemma bsim_5249_00 : halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_0LE1RE_1LC1LF_---1LG_0RG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27671056). vm_cast_no_check (eq_refl (Some true)). Qed.
