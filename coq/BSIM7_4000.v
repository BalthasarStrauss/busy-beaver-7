(* BSIM7_4000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195468878300022 ops=33843029 p=12 *)
Lemma bsim_4000_00 : halts (TM_from_str "1RB0LD_0RC0RE_1LD0RA_1LA0LC_0RF0RG_0LG1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33843045). vm_cast_no_check (eq_refl (Some true)). Qed.
