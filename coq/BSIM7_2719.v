(* BSIM7_2719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6614151286744 ops=26572346 p=12 *)
Lemma bsim_2719_00 : halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0RB_0LG0LF_1LG---_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26572362). vm_cast_no_check (eq_refl (Some true)). Qed.
