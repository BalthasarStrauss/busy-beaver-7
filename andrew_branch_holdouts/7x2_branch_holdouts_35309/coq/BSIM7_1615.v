(* BSIM7_1615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=512907243611 ops=3662906 p=12 *)
Lemma bsim_1615_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE0LG_1LG0LF_0LC---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3662922). vm_cast_no_check (eq_refl (Some true)). Qed.
