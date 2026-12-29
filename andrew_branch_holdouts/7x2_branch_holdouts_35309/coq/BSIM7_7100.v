(* BSIM7_7100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19352977490 ops=264738956 p=12 *)
Lemma bsim_7100_00 : halts (TM_from_str "1RB1RC_1LA1RG_0LF0RD_1LE0RB_0RE1LF_1LG---_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264738972). vm_cast_no_check (eq_refl (Some true)). Qed.
