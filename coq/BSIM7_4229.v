(* BSIM7_4229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135009117053 ops=29850219 p=12 *)
Lemma bsim_4229_00 : halts (TM_from_str "1RB1LG_1LC1RE_0LD1LC_0RA1LF_1RG0RC_---1LE_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850235). vm_cast_no_check (eq_refl (Some true)). Qed.
