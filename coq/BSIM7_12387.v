(* BSIM7_12387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=379071119730250 ops=37936589 p=12 *)
Lemma bsim_12387_00 : halts (TM_from_str "1RB0LF_1RC0RC_1LD1RB_0RD0RE_1RF1LF_1LA1RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37936605). vm_cast_no_check (eq_refl (Some true)). Qed.
