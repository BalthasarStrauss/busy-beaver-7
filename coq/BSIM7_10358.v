(* BSIM7_10358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124701688984 ops=44135139 p=12 *)
Lemma bsim_10358_00 : halts (TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA1LD_0RF0RG_---0LC_1RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44135155). vm_cast_no_check (eq_refl (Some true)). Qed.
