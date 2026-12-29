(* BSIM7_12977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1410470632651 ops=23372618 p=4 *)
Lemma bsim_12977_00 : halts (TM_from_str "1RB1RG_1RC0RF_1LD0LA_1LE0LE_1RB0LD_1RB1RE_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23372634). vm_cast_no_check (eq_refl (Some true)). Qed.
