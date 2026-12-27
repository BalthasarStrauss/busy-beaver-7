(* BSIM7_4890.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36596234321 ops=23227628 p=12 *)
Lemma bsim_4890_00 : halts (TM_from_str "1RB1RC_1LA0RF_---1LD_1RA0LE_1LF1RG_0LD1RC_0RE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
