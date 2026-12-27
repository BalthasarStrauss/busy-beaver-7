(* BSIM7_4933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50806273109 ops=28928230 p=12 *)
Lemma bsim_4933_00 : halts (TM_from_str "1RB1RD_1RC1RA_1LD0RB_0LG1LE_---0LF_1RB1LA_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28928246). vm_cast_no_check (eq_refl (Some true)). Qed.
