(* BSIM7_1527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104337978638 ops=20583869 p=12 *)
Lemma bsim_1527_00 : halts (TM_from_str "1RB0LD_0RC1LA_1LD1RD_1LE0LB_0RF1LE_---1RG_0RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20583885). vm_cast_no_check (eq_refl (Some true)). Qed.
