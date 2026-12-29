(* BSIM7_6687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2510066802481694 ops=180489216 p=12 *)
Lemma bsim_6687_00 : halts (TM_from_str "1RB0LF_0RC0LC_1LD1RE_1RE1LA_1LB0RE_0LG---_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 180489232). vm_cast_no_check (eq_refl (Some true)). Qed.
