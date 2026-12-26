(* BSIM7_1714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74439899928 ops=25418338 p=12 *)
Lemma bsim_1714_00 : halts (TM_from_str "1RB1LA_0RC0RD_1LA1RG_1LE0LA_1LF1LC_---1LD_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25418354). vm_cast_no_check (eq_refl (Some true)). Qed.
