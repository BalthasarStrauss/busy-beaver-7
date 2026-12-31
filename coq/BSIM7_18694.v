(* BSIM7_18694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68648608519831 ops=24253261 p=12 *)
Lemma bsim_18694_00 : halts (TM_from_str "1RB1RG_0RC0RD_1LD0RA_0LE---_1LG0LF_1LA1LG_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24253277). vm_cast_no_check (eq_refl (Some true)). Qed.
