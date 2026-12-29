(* BSIM7_14429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109951278121951 ops=21637309 p=12 *)
Lemma bsim_14429_00 : halts (TM_from_str "1RB1RE_0RC0RG_1LD0RD_1RE---_1RA1LF_1LG0LE_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21637325). vm_cast_no_check (eq_refl (Some true)). Qed.
