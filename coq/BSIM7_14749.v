(* BSIM7_14749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67804373755499 ops=20265137 p=12 *)
Lemma bsim_14749_00 : halts (TM_from_str "1RB0LF_0RC0RF_0RD1RE_1LD0LE_0LA0RE_1LD1LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20265153). vm_cast_no_check (eq_refl (Some true)). Qed.
