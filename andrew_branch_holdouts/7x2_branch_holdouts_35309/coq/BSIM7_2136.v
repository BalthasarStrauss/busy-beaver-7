(* BSIM7_2136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=763636040 ops=9105180 p=8 *)
Lemma bsim_2136_00 : ~ halts (TM_from_str "1RB0RE_1RC1RA_1LD0RC_0RB0LC_1LF0RF_0LD1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 9105196). vm_cast_no_check (eq_refl (Some false)). Qed.
