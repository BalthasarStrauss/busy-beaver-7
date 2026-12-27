(* BSIM7_10337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85165188410528 ops=44052979 p=7 *)
Lemma bsim_10337_00 : halts (TM_from_str "1RB1RA_0RC0LF_1LD0RA_0LE1LF_1LB1LD_0LG0RD_1RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44052995). vm_cast_no_check (eq_refl (Some true)). Qed.
