(* BSIM7_7867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29390551566 ops=583788437 p=12 *)
Lemma bsim_7867_00 : halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1RE0LF_1LA0RG_0LA1RD_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 583788453). vm_cast_no_check (eq_refl (Some true)). Qed.
