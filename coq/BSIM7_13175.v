(* BSIM7_13175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109994989104958 ops=28472532 p=12 *)
Lemma bsim_13175_00 : halts (TM_from_str "1RB1LD_0RC1LE_1LD1RD_1LB0RD_0LA0LF_0LE0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28472548). vm_cast_no_check (eq_refl (Some true)). Qed.
