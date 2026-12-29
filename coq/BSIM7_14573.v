(* BSIM7_14573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35563347544567 ops=20528160 p=12 *)
Lemma bsim_14573_00 : halts (TM_from_str "1RB0RG_0RC1RD_0LD1RC_0RE0RA_1LF---_0LA0LF_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20528176). vm_cast_no_check (eq_refl (Some true)). Qed.
