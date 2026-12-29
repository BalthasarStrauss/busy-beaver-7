(* BSIM7_4911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=659396495757988 ops=68567780 p=12 *)
Lemma bsim_4911_00 : halts (TM_from_str "1RB0RE_1RC0LF_1LD0LA_1LE0LD_1RA1RG_---1LC_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68567796). vm_cast_no_check (eq_refl (Some true)). Qed.
