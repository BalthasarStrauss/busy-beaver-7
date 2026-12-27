(* BSIM7_8593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12838592526684 ops=29720977 p=4 *)
Lemma bsim_8593_00 : halts (TM_from_str "1RB1LD_1RC0RE_0LD0RE_0LA1LA_1RB1LF_0RF0LG_1LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 29720993). vm_cast_no_check (eq_refl (Some true)). Qed.
