(* BSIM7_6528.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26790615810 ops=25452098 p=6 *)
Lemma bsim_6528_00 : halts (TM_from_str "1RB1LC_0RC---_0LD0RF_1LE0LG_0LA0RF_1RE0RF_1LD1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25452114). vm_cast_no_check (eq_refl (Some true)). Qed.
