(* BSIM7_1322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17397627100 ops=264738956 p=12 *)
Lemma bsim_1322_00 : halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LE0RB_1LF0RE_---0LG_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264738972). vm_cast_no_check (eq_refl (Some true)). Qed.
