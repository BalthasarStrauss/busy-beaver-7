(* BSIM7_1617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=683873430997 ops=3662906 p=12 *)
Lemma bsim_1617_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE0LG_1RG0LF_0LC---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3662922). vm_cast_no_check (eq_refl (Some true)). Qed.
