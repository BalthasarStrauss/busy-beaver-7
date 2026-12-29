(* BSIM7_3219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=962500968 ops=27553083 p=12 *)
Lemma bsim_3219_00 : ~ halts (TM_from_str "1RB1RA_1LC1RG_---0LD_1LE0LF_1RF1RA_1LD0LB_0RE1LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 27553099). vm_cast_no_check (eq_refl (Some false)). Qed.
