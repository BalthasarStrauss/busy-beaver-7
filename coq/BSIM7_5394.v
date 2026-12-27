(* BSIM7_5394.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5394) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72176144730 ops=26151920 p=12 *)
Lemma bsim_5394_00 : halts (TM_from_str "1RB0LG_1LC1RB_---1RD_1LF0RE_0LF1RG_1LA1LD_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151936). vm_cast_no_check (eq_refl (Some true)). Qed.
