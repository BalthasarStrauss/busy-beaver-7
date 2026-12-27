(* BSIM7_7707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138706803827078 ops=28614223 p=12 *)
Lemma bsim_7707_00 : halts (TM_from_str "1RB0LD_0RC---_1RD0RF_1LE1RG_0LA0LE_0RE0LF_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28614239). vm_cast_no_check (eq_refl (Some true)). Qed.
