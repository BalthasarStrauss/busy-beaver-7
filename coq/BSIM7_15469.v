(* BSIM7_15469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19796464799410 ops=21684100 p=12 *)
Lemma bsim_15469_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LA0RG_1LB0LE_0LF0RF_1LG---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21684116). vm_cast_no_check (eq_refl (Some true)). Qed.
