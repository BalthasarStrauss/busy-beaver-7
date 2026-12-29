(* BSIM7_11702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12510025652920 ops=22483268 p=8 *)
Lemma bsim_11702_00 : halts (TM_from_str "1RB1LB_0RC0LF_1LD0RD_0RE1RA_---1LC_0LG1LC_0RA1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22483284). vm_cast_no_check (eq_refl (Some true)). Qed.
