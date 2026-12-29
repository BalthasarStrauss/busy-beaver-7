(* BSIM7_1688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=2736128835 ops=4040826 p=6 *)
Lemma bsim_1688_00 : ~ halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE0LC_0RD---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 4040842). vm_cast_no_check (eq_refl (Some false)). Qed.
