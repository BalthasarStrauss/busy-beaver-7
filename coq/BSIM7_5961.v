(* BSIM7_5961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24145616556 ops=27128354 p=12 *)
Lemma bsim_5961_00 : halts (TM_from_str "1RB0LG_0RC1RE_0RD0RF_1LA1RD_0RF---_1RD0LA_1LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27128370). vm_cast_no_check (eq_refl (Some true)). Qed.
