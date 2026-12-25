(* BSIM7_435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=296039620935 ops=86371171 p=12 *)
Lemma bsim_435_00 : halts (TM_from_str "1RB0RD_1LC0RE_---1RA_1LE0RB_1LF1LA_0LG1LF_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86371187). vm_cast_no_check (eq_refl (Some true)). Qed.
