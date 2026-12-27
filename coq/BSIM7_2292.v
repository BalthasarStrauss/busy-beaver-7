(* BSIM7_2292.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=457067311757813 ops=31952863 p=12 *)
Lemma bsim_2292_00 : halts (TM_from_str "1RB---_1LB0LC_1LD0RA_0LE1LF_1LF0LG_1RC0RF_1RG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31952879). vm_cast_no_check (eq_refl (Some true)). Qed.
