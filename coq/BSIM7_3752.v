(* BSIM7_3752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122472505695 ops=31407478 p=8 *)
Lemma bsim_3752_00 : halts (TM_from_str "1RB0LC_0LC1RD_0LE1LD_1LA0RE_1LF0RG_0LG---_1LA1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31407494). vm_cast_no_check (eq_refl (Some true)). Qed.
