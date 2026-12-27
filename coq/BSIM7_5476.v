(* BSIM7_5476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95439207477566 ops=34774560 p=12 *)
Lemma bsim_5476_00 : halts (TM_from_str "1RB1LF_1LC0RB_0RE1LD_1LA0LG_1LA1RD_0LE0LC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34774576). vm_cast_no_check (eq_refl (Some true)). Qed.
