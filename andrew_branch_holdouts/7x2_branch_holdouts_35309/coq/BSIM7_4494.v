(* BSIM7_4494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59734367791 ops=54137360 p=12 *)
Lemma bsim_4494_00 : halts (TM_from_str "1RB1LA_1RC0RE_0LD1RG_---1RE_1LF1RE_0LE0LA_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54137376). vm_cast_no_check (eq_refl (Some true)). Qed.
