(* BSIM7_8199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=182863294381752 ops=38342624 p=12 *)
Lemma bsim_8199_00 : halts (TM_from_str "1RB1LF_1RC0RB_0RD0RF_1LE1RG_0LA0RB_0LA0LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38342640). vm_cast_no_check (eq_refl (Some true)). Qed.
